#!/usr/bin/env python3
"""Write a receipt for the reviewed overview-film assets."""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
MEDIA_ROOT = Path(__file__).resolve().parent
DEFAULT_OUTPUT = MEDIA_ROOT / "render-receipt.json"
DEFAULT_ASSET_ROOT = MEDIA_ROOT / "delivery"
SCHEMA = "formalslt-overview-render-receipt-v5"

SOURCE_PATHS = (
    MEDIA_ROOT / "TRANSCRIPT.md",
    MEDIA_ROOT / "extract_facts.py",
    MEDIA_ROOT / "facts.json",
    MEDIA_ROOT / "formalslt_overview.py",
    MEDIA_ROOT / "manim.cfg",
    MEDIA_ROOT / "render.sh",
    MEDIA_ROOT / "requirements.txt",
    MEDIA_ROOT / "test_formalslt_overview_source.py",
    MEDIA_ROOT / "write_render_receipt.py",
    MEDIA_ROOT / "delivery/formalslt-overview.vtt",
)

ASSET_SPECS = (
    (
        "main",
        "formalslt-overview.mp4",
        "media/formalslt-overview/delivery/formalslt-overview.mp4",
        (1920, 1080),
    ),
    (
        "poster",
        "formalslt-overview-poster.jpg",
        "media/formalslt-overview/delivery/formalslt-overview-poster.jpg",
        (1200, 675),
    ),
)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def version_line(*command: str) -> str:
    output = subprocess.run(
        command,
        check=True,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    ).stdout
    return output.splitlines()[0].strip()


def media_metadata(
    role: str,
    path: Path,
    receipt_path: str,
    expected_size: tuple[int, int],
    ffprobe_bin: str,
) -> dict[str, object]:
    probe = subprocess.run(
        [
            ffprobe_bin,
            "-v",
            "error",
            "-show_entries",
            (
                "format=duration,size:"
                "stream=codec_type,codec_name,width,height,r_frame_rate,pix_fmt"
            ),
            "-of",
            "json",
            str(path),
        ],
        check=True,
        text=True,
        stdout=subprocess.PIPE,
    )
    payload = json.loads(probe.stdout)
    streams = payload.get("streams", [])
    video_streams = [
        stream for stream in streams if stream.get("codec_type") == "video"
    ]
    if len(video_streams) != 1:
        raise SystemExit(f"{role} must contain exactly one video stream")
    if len(streams) != 1:
        raise SystemExit(f"{role} must not contain an audio or other stream")
    video = video_streams[0]
    actual_size = (video["width"], video["height"])
    if actual_size != expected_size:
        raise SystemExit(
            f"unexpected {role} dimensions: {actual_size}, expected {expected_size}"
        )
    metadata: dict[str, object] = {
        "role": role,
        "path": receipt_path,
        "sha256": sha256(path),
        "bytes": path.stat().st_size,
        "codec": video["codec_name"],
        "width": video["width"],
        "height": video["height"],
    }
    if role == "main":
        if video["codec_name"] != "h264" or video.get("pix_fmt") != "yuv420p":
            raise SystemExit(
                f"{role} must be mobile H.264 yuv420p, got "
                f"{video['codec_name']} {video.get('pix_fmt')}"
            )
        if video.get("r_frame_rate") != "30/1":
            raise SystemExit(
                f"{role} must be 30 fps, got {video.get('r_frame_rate')}"
            )
        metadata["r_frame_rate"] = video["r_frame_rate"]
        metadata["pix_fmt"] = video["pix_fmt"]
        metadata["duration_seconds"] = payload["format"]["duration"]
    return metadata


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--asset-root",
        type=Path,
        default=DEFAULT_ASSET_ROOT,
        help="directory containing the rendered delivery assets",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_OUTPUT,
        help="receipt path (may be inside a staging directory)",
    )
    parser.add_argument(
        "--manim-bin",
        default="manim",
        help="resolved Manim executable used for the render",
    )
    parser.add_argument(
        "--ffmpeg-bin",
        default="ffmpeg",
        help="resolved FFmpeg executable used for the delivery encode",
    )
    parser.add_argument(
        "--ffprobe-bin",
        default="ffprobe",
        help="resolved FFprobe executable used to validate the delivery encode",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    asset_root = args.asset_root.resolve()
    output = args.output.resolve()
    assets = tuple(
        (role, asset_root / filename, receipt_path, expected_size)
        for role, filename, receipt_path, expected_size in ASSET_SPECS
    )
    asset_paths = tuple(path for _role, path, _receipt_path, _size in assets)
    for path in (*SOURCE_PATHS, *asset_paths):
        if not path.is_file():
            raise SystemExit(f"missing render input or output: {path}")

    facts = json.loads((MEDIA_ROOT / "facts.json").read_text(encoding="utf-8"))
    receipt = {
        "schema": SCHEMA,
        "fact_commit": facts["commit"],
        "source": {
            str(path.relative_to(ROOT)): {
                "sha256": sha256(path),
                "bytes": path.stat().st_size,
            }
            for path in SOURCE_PATHS
        },
        "assets": [
            media_metadata(role, path, receipt_path, expected_size, args.ffprobe_bin)
            for role, path, receipt_path, expected_size in assets
        ],
        "audio": "none; the film is silent and ships a caption track",
        "renderer": {
            "python": platform.python_version(),
            "manim": version_line(args.manim_bin, "--version"),
            "ffmpeg": version_line(args.ffmpeg_bin, "-version"),
            "ffprobe": version_line(args.ffprobe_bin, "-version"),
            "display_font": "Avenir Next",
            "code_font": "Menlo",
        },
    }
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    try:
        display_path = output.relative_to(ROOT)
    except ValueError:
        display_path = output
    print(f"wrote {display_path}")


if __name__ == "__main__":
    main()
