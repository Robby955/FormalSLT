"""Collect pinned Lean and mathlib dependency notices in an unpacked local wheel.

Call after installing the checker into the unpacked tree and before wheel pack.
The toolchain's full notices include libraries used only during the build.
"""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]


def collect(root: Path) -> None:
    (info,) = root.glob("formalslt-*.dist-info")
    metadata = info / "METADATA"
    header, separator, body = metadata.read_text(encoding="utf-8").partition("\n\n")
    if not separator or "License-File: LICENSE" not in header.splitlines():
        raise ValueError("Expected the portable wheel and its FormalSLT license")
    checker = root / "formalslt" / "bin" / "verify-brier"
    digest = hashlib.sha256()
    with checker.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)

    toolchain = (PROJECT / "lean-toolchain").read_text().strip()
    prefix = Path(subprocess.check_output(
        ["lean", "--print-prefix"], text=True, cwd=PROJECT,
    ).strip())
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=PROJECT).strip()
    if f"version {toolchain.split(':')[-1].removeprefix('v')}," not in version:
        raise ValueError(f"Expected {toolchain}, got {version}")

    files = {"lean/LICENSE": prefix / "LICENSE", "lean/LICENSES": prefix / "LICENSES"}
    sources = [
        "FormalSLT native Brier verifier",
        f"SHA-256  {digest.hexdigest()}",
        "",
        f"Lean  {toolchain}",
        version,
        "https://github.com/leanprover/lean4",
        "",
        "The verifier statically links the Lean runtime and GNU MP.",
        "lean/LICENSES includes the toolchain's complete third-party notices,",
        "including components used only at build time.",
        "",
        "Mathlib and its locked Lake dependency set",
    ]
    packages = PROJECT / ".lake" / "packages"
    locked = json.loads((PROJECT / "lake-manifest.json").read_bytes())["packages"]
    pins = {pkg["name"]: pkg for pkg in locked}
    dependencies = json.loads((packages / "mathlib" / "lake-manifest.json").read_bytes())
    names = {"mathlib", *(pkg["name"] for pkg in dependencies["packages"])}
    for name in sorted(names):
        if not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise ValueError(f"Unexpected package name {name!r}")
        pkg = pins[name]
        location = packages / name
        revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=location, text=True,
        ).strip()
        if revision != pkg["rev"]:
            raise ValueError(f"{name} does not match the pinned revision")
        sources.append(f"{name}  {pkg['url'].removesuffix('.git')}/tree/{revision}")
        files[f"{name}/LICENSE"] = location / "LICENSE"
        for notice in ("NOTICE", "NOTICE.txt", "NOTICE.md"):
            if (location / notice).is_file():
                files[f"{name}/{notice}"] = location / notice

    destination = info / "licenses" / "native"
    destination.mkdir()
    (destination / "SOURCES.txt").write_text("\n".join(sources) + "\n", encoding="utf-8")
    for name, source in files.items():
        target = destination / name
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(source.read_bytes())
    extra = "".join(f"\nLicense-File: native/{name}" for name in sorted([*files, "SOURCES.txt"]))
    metadata.write_text(header + extra + separator + body, encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("unpacked", type=Path, help="Directory containing the wheel's .dist-info")
    collect(parser.parse_args().unpacked)
