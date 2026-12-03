#!/usr/bin/env bash
set -euo pipefail

ROOT="$(git rev-parse --show-toplevel)"
MODE="${1:-review}"
HERE="media/formalslt-overview"
SOURCE="$HERE/formalslt_overview.py"
CONFIG="$HERE/manim.cfg"
OUT_DIR="$HERE/out"
MEDIA_DIR="$HERE/media"
SERIES="$OUT_DIR/series.json"
RELEASE_STAGE=""

cleanup_release_stage() {
  if [[ -n "$RELEASE_STAGE" && -d "$RELEASE_STAGE" ]]; then
    rm -rf -- "$RELEASE_STAGE"
  fi
}

trap cleanup_release_stage EXIT

if [[ -z "${MANIM_BIN:-}" ]]; then
  MANIM_BIN="$(command -v manim || true)"
fi
if [[ -z "$MANIM_BIN" && -x /Library/Frameworks/Python.framework/Versions/3.13/bin/manim ]]; then
  MANIM_BIN=/Library/Frameworks/Python.framework/Versions/3.13/bin/manim
fi
if [[ -z "$MANIM_BIN" ]]; then
  echo "manim was not found; install $HERE/requirements.txt" >&2
  exit 1
fi

if [[ -z "${FFMPEG_BIN:-}" ]]; then
  FFMPEG_BIN="$(command -v ffmpeg || true)"
fi
if [[ -z "$FFMPEG_BIN" ]]; then
  echo "ffmpeg was not found" >&2
  exit 1
fi

if [[ -z "${FFPROBE_BIN:-}" ]]; then
  FFPROBE_BIN="$(command -v ffprobe || true)"
fi
if [[ -z "$FFPROBE_BIN" ]]; then
  echo "ffprobe was not found" >&2
  exit 1
fi

cd "$ROOT"
mkdir -p "$OUT_DIR"
python3 "$HERE/extract_facts.py" --series "$SERIES"
export FORMALSLT_OVERVIEW_SERIES="$ROOT/$SERIES"

# Text outlines are cached by content alone, so outlines laid out on another
# canvas size would be reused.  Clear the cache before every render.
rm -rf -- "$MEDIA_DIR/texts"

render_movie() {
  local fps="$1"
  local output="$2"

  "$MANIM_BIN" --config_file "$CONFIG" \
    -qh --resolution 1920,1080 --fps "$fps" --format mp4 \
    --output_file "$output" "$SOURCE" FormalSLTOverview

  local rendered
  rendered="$(find "$MEDIA_DIR/videos" -type f -name "$output" -print -quit)"
  if [[ -z "$rendered" ]]; then
    echo "render completed without the expected output: $output" >&2
    exit 1
  fi
  cp "$rendered" "$OUT_DIR/$output"
}

render_poster() {
  local output="formalslt-overview-poster.png"
  "$MANIM_BIN" --config_file "$CONFIG" \
    -qh --resolution 1920,1080 --fps 30 --format png --save_last_frame \
    --output_file "$output" "$SOURCE" FormalSLTPoster

  local rendered
  rendered="$(find "$MEDIA_DIR/images" -type f -name "$output" -print -quit)"
  if [[ -z "$rendered" ]]; then
    echo "poster render completed without the expected output: $output" >&2
    exit 1
  fi
  cp "$rendered" "$OUT_DIR/$output"
}

# The film is silent: the delivery encode carries one video stream.
stage_movie() {
  local input="$1"
  local output="$2"
  "$FFMPEG_BIN" -hide_banner -loglevel error -y -i "$input" \
    -map 0:v:0 -an -c:v libx264 -preset slow -crf 20 \
    -pix_fmt yuv420p -movflags +faststart "$output"
}

publish_release_asset_set() {
  local stage="$1"
  local backup="$stage/previous"
  local names=(
    "formalslt-overview.mp4"
    "formalslt-overview-poster.jpg"
    "render-receipt.json"
    "site-formalslt-overview.mp4"
    "site-formalslt-overview-poster.jpg"
    "site-formalslt-overview.vtt"
  )
  local destinations=(
    "$HERE/delivery/formalslt-overview.mp4"
    "$HERE/delivery/formalslt-overview-poster.jpg"
    "$HERE/render-receipt.json"
    "docs/site/assets/formalslt-overview.mp4"
    "docs/site/assets/formalslt-overview-poster.jpg"
    "docs/site/assets/formalslt-overview.vtt"
  )
  local index
  local rollback_index

  mkdir -p "$backup"
  for index in "${!destinations[@]}"; do
    if [[ -f "${destinations[$index]}" ]]; then
      ln "${destinations[$index]}" "$backup/$index"
    fi
  done

  for index in "${!destinations[@]}"; do
    if ! mv -f -- "$stage/${names[$index]}" "${destinations[$index]}"; then
      for rollback_index in "${!destinations[@]}"; do
        rm -f -- "${destinations[$rollback_index]}"
        if [[ -f "$backup/$rollback_index" ]]; then
          mv -- "$backup/$rollback_index" "${destinations[$rollback_index]}"
        fi
      done
      echo "release asset promotion failed; restored the previous complete set" >&2
      return 1
    fi
  done
}

case "$MODE" in
  review)
    render_movie 10 formalslt-overview-review.mp4
    echo "$OUT_DIR/formalslt-overview-review.mp4"
    ;;
  final)
    render_movie 30 formalslt-overview-1080p.mp4
    echo "$OUT_DIR/formalslt-overview-1080p.mp4"
    ;;
  poster)
    render_poster
    echo "$OUT_DIR/formalslt-overview-poster.png"
    ;;
  release)
    render_movie 30 formalslt-overview-1080p.mp4
    render_poster
    RELEASE_STAGE="$(mktemp -d "$OUT_DIR/release-stage.XXXXXX")"
    stage_movie \
      "$OUT_DIR/formalslt-overview-1080p.mp4" \
      "$RELEASE_STAGE/formalslt-overview.mp4"
    "$FFMPEG_BIN" -hide_banner -loglevel error -y \
      -i "$OUT_DIR/formalslt-overview-poster.png" \
      -vf scale=1200:675 -frames:v 1 -q:v 2 \
      "$RELEASE_STAGE/formalslt-overview-poster.jpg"
    python3 "$HERE/write_render_receipt.py" \
      --asset-root "$RELEASE_STAGE" \
      --output "$RELEASE_STAGE/render-receipt.json" \
      --manim-bin "$MANIM_BIN" \
      --ffmpeg-bin "$FFMPEG_BIN" \
      --ffprobe-bin "$FFPROBE_BIN"
    ln "$RELEASE_STAGE/formalslt-overview.mp4" \
      "$RELEASE_STAGE/site-formalslt-overview.mp4"
    ln "$RELEASE_STAGE/formalslt-overview-poster.jpg" \
      "$RELEASE_STAGE/site-formalslt-overview-poster.jpg"
    cp "$HERE/delivery/formalslt-overview.vtt" \
      "$RELEASE_STAGE/site-formalslt-overview.vtt"
    publish_release_asset_set "$RELEASE_STAGE"
    echo "$HERE/delivery/formalslt-overview.mp4"
    echo "$HERE/delivery/formalslt-overview-poster.jpg"
    ;;
  *)
    echo "usage: $0 [review|final|poster|release]" >&2
    exit 2
    ;;
esac
