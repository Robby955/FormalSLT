# FormalSLT overview film

A 38-second silent film about one result: an empirical-Bernstein PAC-Bayes
bound that holds at every sample size at once, for observations with any
distribution. It has four shots: the problem, the answer, the Lean statement
with its axiom report, and the close.

## Where the content comes from

`extract_facts.py` reads everything from commit
`c1f9fe5601e436e9dc18aadea670323912c594ce` with `git show`: the Lean statement
of `exists_generalInfiniteEmpiricalBernstein_event`, its entry in the axiom
gate, the theorem count, the replay benchmark and the occupancy predictions.
It then replays 2,000 streams with fixed seeds and writes `facts.json`. CI
reruns the extractor and fails if `facts.json` changes. The film source prints
only what `facts.json` and the series file contain.

The inequality on screen is a Lean theorem. The percentages, counts and curves
are floating-point measurements on simulated streams.

## Render

Requirements: Python 3.13, Manim Community 0.20.1, FFmpeg, and the Avenir Next
and Menlo fonts included with macOS.

```bash
python3 -m pip install -r media/formalslt-overview/requirements.txt
./media/formalslt-overview/render.sh review
./media/formalslt-overview/render.sh release
python3 media/formalslt-overview/test_formalslt_overview_source.py
```

`review` writes a 10 fps copy under `out/`. `release` renders the film and
the poster, encodes the delivery files, writes `render-receipt.json`, and
replaces the files in `delivery/` and `docs/site/assets/` together. Every
render uses the 1920 by 1080 canvas, because Manim lays text out on a canvas
of the output size and wraps it on a smaller one.

Rendered pixels depend on the macOS system fonts, so they are not promised to
match bit for bit on another machine. The receipt records the renderer
versions and the hashes of the sources and outputs.

## Files

- `formalslt_overview.py`: the four shots and the poster.
- `extract_facts.py`, `facts.json`: the extractor and what it found.
- `TRANSCRIPT.md`, `delivery/formalslt-overview.vtt`: the text of the film.
- `delivery/`: the film and the poster that the README and the site show.
