"""Add the compiled native checker to a portable wheel in a temporary tree."""

import argparse
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("wheel", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--out", type=Path, default=Path("dist"))
    args = parser.parse_args()
    machine = platform.machine()
    if sys.platform == "darwin" and machine == "arm64":
        tag = "macosx_15_0_arm64"
    elif sys.platform == "linux" and machine in {"x86_64", "aarch64"}:
        tag = f"linux_{machine}"
    else:
        parser.error("build on Apple Silicon or Linux on x86-64 or AArch64")
    if not args.wheel.name.endswith("-py3-none-any.whl"):
        parser.error("expected the portable Python wheel")
    command = [sys.executable, "-m", "wheel"]
    with tempfile.TemporaryDirectory() as temp:
        subprocess.run([*command, "unpack", str(args.wheel), "-d", temp], check=True)
        (root,) = Path(temp).iterdir()
        (metadata,) = root.glob("*.dist-info/WHEEL")
        lines = metadata.read_text().splitlines()
        if "Root-Is-Purelib: true" not in lines or "Tag: py3-none-any" not in lines:
            parser.error("unexpected portable metadata")
        lines[lines.index("Root-Is-Purelib: true")] = "Root-Is-Purelib: false"
        lines[lines.index("Tag: py3-none-any")] = f"Tag: py3-none-{tag}"
        metadata.write_text("\n".join(lines) + "\n")
        target = root / "formalslt/bin/verify-brier"
        target.parent.mkdir()
        shutil.copyfile(args.checker, target)
        target.chmod(0o755)
        collector = (
            Path(__file__).resolve().parents[1] / "scripts/collect_native_notices.py"
        )
        subprocess.run([sys.executable, str(collector), str(root)], check=True)
        args.out.mkdir(parents=True, exist_ok=True)
        subprocess.run([*command, "pack", str(root), "-d", str(args.out)], check=True)


if __name__ == "__main__":
    main()
