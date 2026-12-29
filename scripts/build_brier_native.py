#!/usr/bin/env python3
"""Build the fixed Lean row verifier for macOS or Linux with the original initializers.

Run from a patched FormalSLT checkout after "lake exe cache get". Requires the
pinned Lean 4.32.2 toolchain, Python 3.11+ and Clang.
"""

import argparse
import concurrent.futures
import hashlib
import os
import platform
import re
import subprocess
from pathlib import Path

MAIN = Path("scripts/VerifyBrierRows.lean")
MAIN_MODULE = "scripts.VerifyBrierRows"
BUILD = Path(".lake/build/brier-native")


def capture(*command: str | Path) -> str:
    return subprocess.check_output(command, text=True).strip()


def closure(entry: Path) -> dict[str, Path]:
    """Traverse Lean-generated import headers. Toolchain libraries come from leanc."""
    roots = [Path(".lake/build/ir"), *sorted(Path(".lake/packages").glob("*/.lake/build/ir"))]
    modules: dict[str, Path] = {}

    def add(name: str) -> None:
        if name in modules or name.split(".")[0] in {"Init", "Lean", "Std", "Lake"}:
            return
        relative = Path(name.replace(".", "/") + ".c")
        source = entry if name == MAIN_MODULE else next(
            (root / relative for root in roots if (root / relative).is_file()), None
        )
        if source is None:
            raise FileNotFoundError(f"Missing C for {name}. Fetch the pinned mathlib cache.")
        with source.open(encoding="utf-8") as stream:
            if (stream.readline().strip() != "// Lean compiler output"
                    or stream.readline().strip() != f"// Module: {name}"):
                raise ValueError(f"Unexpected generated module header in {source}")
            imports = stream.readline()
        if not imports.startswith("// Imports:"):
            raise ValueError(f"Missing generated imports in {source}")
        modules[name] = source
        for dep in re.findall(r"import (?:all )?([A-Za-z0-9._']+)", imports):
            add(dep)

    add(MAIN_MODULE)
    return modules


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path(".lake/build/bin/verify-brier-rows"))
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=4)
    args = parser.parse_args()
    mac = (platform.system(), platform.machine()) == ("Darwin", "arm64")
    if not mac and (platform.system() != "Linux" or platform.machine() not in {"x86_64", "aarch64"}):
        parser.error("Requires Apple Silicon or Linux on x86-64 or AArch64")
    if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.32.2":
        parser.error("This recipe is specific to Lean 4.32.2")
    os.environ["LEAN_NUM_THREADS"] = str(args.jobs)
    BUILD.mkdir(parents=True, exist_ok=True)
    entry = BUILD / "VerifyBrierRows.c"
    imports = re.findall(r"^import (FormalSLT\.[A-Za-z0-9._]+)$", MAIN.read_text(), re.MULTILINE)
    if not imports:
        parser.error("Expected FormalSLT imports in the checker")
    subprocess.run(["lake", "build", *imports], check=True)
    subprocess.run(["lake", "env", "lean", "-c", entry, MAIN], check=True)
    modules = closure(entry)
    print(f"Compiling {len(modules)} Lean-generated units", flush=True)
    prefix = Path(capture("lean", "--print-prefix"))
    clang = capture("xcrun", "-f", "clang") if mac else "clang"
    target = ["-mmacosx-version-min=15.0"] if mac else ["-fPIC", "-ffunction-sections", "-fdata-sections"]
    common = [clang, *target, "-fvisibility=hidden", "-ffp-contract=off", "-O0",
              f"-ffile-prefix-map={prefix}=/lean", f"-ffile-prefix-map={Path.cwd()}=/src",
              "-I", prefix / "include"]
    header = BUILD / "lean.h.pch"
    subprocess.run([*common, "-x", "c-header", prefix / "include/lean/lean.h", "-o", header], check=True)
    # Object names include the compiler, platform and complete generated input.
    key = hashlib.sha256(repr(common).encode())
    for version in [capture(clang, "--version"), capture("lean", "--version"), capture("xcrun", "--show-sdk-version") if mac else platform.machine()]:
        key.update(version.encode())

    def compile_unit(item: tuple[str, Path]) -> Path:
        name, source = item
        digest = key.copy()
        digest.update(source.read_bytes())
        obj = BUILD / f"{name}-{digest.hexdigest()[:24]}.o"
        if not obj.exists():
            partial = obj.with_suffix(".tmp")
            subprocess.run([*common, "-include-pch", header, "-c", source, "-o", partial], check=True)
            partial.replace(obj)
        return obj

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        objects = list(pool.map(compile_unit, modules.items()))
    inputs = BUILD / "objects.txt"
    inputs.write_text("".join(f"{obj}\n" for obj in objects))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if mac:
        subprocess.run([prefix / "bin/leanc", *target, f"-Wl,-dead_strip,-filelist,{inputs}",
                        "-o", args.output], check=True)
        subprocess.run(["strip", "-x", args.output], check=True)
        subprocess.run(["codesign", "--force", "--sign", "-", "--timestamp=none", args.output], check=True)
        subprocess.run(["codesign", "--verify", "--strict", args.output], check=True)
        libs = {line.split()[0] for line in capture("otool", "-L", args.output).splitlines()[1:]}
        if not libs <= {"/usr/lib/libSystem.B.dylib", "/usr/lib/libc++.dylib"}:
            raise RuntimeError(f"Unexpected dynamic dependencies {libs}")
    else:
        subprocess.run([prefix / "bin/leanc", f"@{inputs}", "-Wl,--gc-sections",
                        "-o", args.output], check=True)
        subprocess.run(["strip", "--strip-unneeded", args.output], check=True)
        libraries = capture("ldd", args.output)
        if "not found" in libraries or "libleanshared" in libraries or str(prefix) in libraries:
            raise RuntimeError(f"Checker depends on a missing or toolchain library: {libraries}")
        print(libraries)
    with args.output.open("rb") as handle:
        print(f"{hashlib.file_digest(handle, 'sha256').hexdigest()}  {args.output}")


if __name__ == "__main__":
    main()
