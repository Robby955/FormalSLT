"""Offline, script-free presentation of a rechecked report."""

from fractions import Fraction
from html import escape
from shlex import join

from .api import Report


def _percent(value: Fraction) -> str:
    # Never round a confidence level to 100%.
    if (value * 10**6).denominator == 1:
        return f"{float(value * 100):.4f}".rstrip("0").rstrip(".") + "%"
    return str(value)


def _command(r: Report) -> str:
    args = [
        "formalslt-verify",
        "predictions.csv",
        "--receipt",
        ".",
        "--method",
        r.method,
        "--delta",
        str(1 - r.confidence),
        "--scale",
        str(r.scale),
    ]
    args.extend(f"--model={m}" for m in r.models)
    if r.selection == "optimize":
        args.append("--optimize-weights")
    elif r.weights is not None:
        args.extend(["--weights", *map(str, r.weights)])
    if r.fixed_upper is not None:
        args.extend(["--fixed-horizon", str(r.rows)])
    return join([*args, "--expected-sha256", r.input_sha256])


def render(r: Report, title: str | None) -> str:
    labels = {"quarter": "Quarter tilt", "stitched": "Stitched", "product": "Product"}
    selection = {
        "optimize": "Optimized blend",
        "weighted": "Supplied blend",
        "best": "Selected model",
    }[r.selection]
    context = f" &nbsp; / &nbsp; {escape(title)}" if title else ""
    exact = ""
    if r.weights is None:
        forecast = escape(str(r.selected_model))
    else:
        pairs = tuple(zip(r.models, r.weights, strict=True))
        forecast = " &nbsp;+&nbsp; ".join(
            f"{escape(name)} <span>{float(w):.2%}</span>" for name, w in pairs
        )
        exact = "<br>Exact weights &nbsp; " + ", ".join(
            f"{escape(name)} {w}" for name, w in pairs
        )
    note = ""
    if r.method == "adaptive":
        note = (
            f"Each method uses {_percent(r.component_confidence)} confidence. "
            f"{labels[r.applied_method]} supplied the reported limit. "
        )
        if r.selection == "optimize":
            note += "Each method optimizes its own weights."
    elif r.method == "product":
        note = "The product bound covers every convex blend of the declared models."
    if r.weights is not None:
        note += " Weights are shown to two decimal places."
    if r.anytime_upper >= 1:
        note += " The limit is at least 1, so it adds no information beyond the Brier loss range."
    if r.fixed_upper is not None:
        note += (
            f" The separate fixed-horizon limit is {float(r.fixed_upper):.6f} "
            f"at {_percent(r.component_confidence)} confidence with {r.rows:,} rows fixed in advance."
        )
    # Every bar begins at zero. Labels carry the actual numbers.
    largest = max(value for _, value in r.component_bounds)

    def bar(label: str, value: Fraction, style: str) -> str:
        width = float(100 * value / largest) if largest else 0
        return (
            f'<div class="bar {style}"><span>{label}</span><div class="track">'
            f'<div style="width:{width:.5f}%"></div></div><b>{float(value):.6f}</b></div>'
        )

    chart = bar("Observed mean", r.mean_brier, "observed")
    for name, value in sorted(r.component_bounds, key=lambda item: item[1]):
        chart += bar(
            labels[name] + " limit", value, "chosen" if name == r.applied_method else ""
        )
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'">
<title>FormalSLT · Brier risk · {r.input_sha256[:10]}</title>
<style>{_STYLE}</style></head><body><main>
<header><strong>FormalSLT</strong><small>Checked at export &nbsp; / &nbsp; {r.rows:,} rows</small></header>
<section>
<div class="eyebrow">Brier risk &nbsp; / &nbsp; {selection}{context}</div>
<h1>{float(r.anytime_upper):.6f}</h1>
<p class="lead">{_percent(r.confidence)} anytime upper limit on expected Brier loss</p>
<p class="forecast">{forecast}</p>
</section>
<section><h2>Observed loss and upper limits</h2>
{chart}
<p class="note">Lower is better. The observed mean is for the reported forecast. {note.strip()}</p>
</section>
<section><h2>What this covers</h2>
<p>Expected squared probability error on a fresh row, using forecasts rounded to a scale of {r.scale:,}.
The guarantee covers all eligible prefixes under one fixed procedure. It assumes independent rows
from the same law and a model catalog fixed before evaluation.</p>
<p>File verification cannot establish forecast timing, row alignment or the sampling assumptions.</p>
</section>
<details><summary>Recheck the report</summary>
<p>This saved page contains no row data. Compare the fingerprint with the original CSV digest
you retained independently. Then run the command from the receipt folder with a trusted installation.</p>
<pre>{escape(_command(r))}</pre>
<p>Exact observed mean &nbsp; {r.mean_brier}<br>Exact upper limit &nbsp; {r.anytime_upper}{exact}</p>
</details>
<footer>CSV SHA-256 <code>{r.input_sha256}</code></footer>
</main></body></html>"""


_STYLE = """
*{box-sizing:border-box}
body{margin:0;background:#f8f8f4;color:#162f36;font:16px/1.5 system-ui,sans-serif}
main{width:min(100% - 40px,780px);margin:auto;padding:30px 0 42px;overflow-wrap:anywhere}
header,footer,section,details{border-bottom:1px solid #ccd6d4;padding:22px 0}
header,footer{display:flex;align-items:center;justify-content:space-between;gap:12px;flex-wrap:wrap}
header{border-color:#162f36;padding-top:0}
strong,h1,h2,.lead{font-family:Georgia,serif;font-weight:normal}
strong{font-size:29px;letter-spacing:-1.2px}
small,footer,.note{color:#476164;font-size:14px}
.eyebrow,summary{font-size:14px;color:#00665d;font-weight:650}
.eyebrow{text-transform:uppercase;letter-spacing:.09em;margin-top:8px}
h1{font-size:clamp(54px,10vw,90px);letter-spacing:-.043em;line-height:1.06;margin:10px 0;color:#00665d}
h2,.lead{font-size:clamp(21px,4vw,26px);line-height:1.25;margin:0 0 14px}
.forecast{font-weight:650;margin-top:20px}
.forecast span{font-weight:400;font-variant-numeric:tabular-nums}
p{margin:10px 0 0}
.bar{display:grid;grid-template-columns:153px 1fr 84px;gap:16px;align-items:center;
  padding:7px 0;font-size:15px;font-variant-numeric:tabular-nums}
.bar b{text-align:right;font-weight:550}
.track{background:#e5eae6;height:9px}
.track div{height:100%;background:#91a4a6}
.observed .track div{background:#233d46}
.chosen{color:#00665d;font-weight:650}
.chosen .track div{background:#00786d}
details{padding:0}summary{cursor:pointer;padding:17px 0}
summary:hover,summary:focus-visible{color:#153b3a;text-decoration:underline}
details[open]{padding-bottom:18px}
footer{border:0}code,pre{font:13px/1.6 ui-monospace,monospace;white-space:pre-wrap;word-break:break-all}
pre{background:#e8efeb;padding:15px;word-break:normal}
@media(max-width:580px){main{padding:20px 0}.bar{grid-template-columns:1fr auto;gap:6px}
  .track{grid-column:1/-1;grid-row:2}header{gap:4px}small{width:100%}}
@page{margin:13mm 15mm}
@media print{body{background:white;font:10.5pt/1.4 system-ui,sans-serif;print-color-adjust:exact}
  main{width:100%;padding:0}section,header,footer{padding:9px 0}
  .bar{padding:4px 0}.forecast{margin-top:10px}.note{font-size:10pt}
  h1{font-size:48px;margin:5px 0}h2,.lead{font-size:18px;margin-bottom:10px}section,details{break-inside:avoid}
  details::details-content{content-visibility:visible;height:auto}pre,code{font-size:8.5pt}pre{padding:10px}summary{padding:8px 0}}
"""
