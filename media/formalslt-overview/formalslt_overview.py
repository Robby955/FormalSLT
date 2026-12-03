#!/usr/bin/env python3
"""FormalSLT overview film: one result, shown and then proved.

Four silent shots, 38 seconds in all.

1. The problem: a textbook 95% bound read after every observation.
2. The answer: one bound stated for every sample size at once.
3. The proof: the Lean statement and its axiom report.
4. The close.

Every number and the Lean text come from ``facts.json``.  The curves come from
the series file written by ``extract_facts.py --series``.  Nothing that the
film prints is typed into this file.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path

from manim import (
    LEFT,
    RIGHT,
    UP,
    FadeIn,
    FadeOut,
    Line,
    RoundedRectangle,
    Scene,
    Text,
    ValueTracker,
    VGroup,
    VMobject,
    always_redraw,
    config,
    linear,
)


MEDIA_ROOT = Path(__file__).resolve().parent
FACTS = json.loads((MEDIA_ROOT / "facts.json").read_text(encoding="utf-8"))
SERIES_PATH = Path(
    os.environ.get("FORMALSLT_OVERVIEW_SERIES", MEDIA_ROOT / "out" / "series.json")
)

# Dark chart surface, two text inks, recessive grid, and three series colours
# that stay apart under the common colour-vision deficiencies.
SURFACE, INK, INK2 = "#191919", "#efefef", "#9c9c9c"
GRID, AXIS, PANEL = "#303030", "#474747", "#222222"
BOUND_C, TRUTH_C, LOOKS_C, GOOD = "#338ced", "#e76624", "#00a888", "#53c556"
SANS, MONO = "Avenir Next", "Menlo"

config.background_color = SURFACE

# Plot rectangle in scene units; the frame is 14.22 by 8.
OX, OY, W, H = -6.2, -1.75, 12.4, 3.8
HEAD_Y, SUB_Y, SUB_STEP = 3.42, 2.92, 0.32
STRIP_Y, STRIP_ROW_1, STRIP_ROW_2 = -3.34, -3.17, -3.58
SAFE_X, SAFE_Y = 6.85, 3.9
SWEEP_STEPS = 900
CODE_SIZE, CODE_LINE_SPACING = 14, 0.45

# Seconds.  TRANSCRIPT.md and the caption track follow these.
PROBLEM = {"head": 0.5, "frame": 0.7, "sweep": 4.2, "pause": 0.3, "strip": 0.6,
           "hold": 2.6, "out": 0.5}
ANSWER = {"head": 0.5, "frame": 0.7, "sweep": 6.0, "pause": 0.3, "tally": 0.5,
          "strip": 0.6, "hold": 2.6, "out": 0.5}
PROOF = {"head": 0.5, "code": 0.8, "pause": 0.4, "note": 0.45, "read": 0.65,
         "strip": 0.6, "hold": 2.6, "out": 0.5}
CLOSE = {"in": 0.7, "hold": 4.2}

REPLAY = FACTS["replay"]
TEXTBOOK = REPLAY["textbook_bound"]
THEOREM = FACTS["theorem"]


def load_series() -> dict:
    if not SERIES_PATH.is_file():
        raise SystemExit(
            f"missing {SERIES_PATH}; run extract_facts.py --series {SERIES_PATH}"
        )
    series = json.loads(SERIES_PATH.read_text(encoding="utf-8"))
    if series["commit"] != FACTS["commit"]:
        raise SystemExit("the series file and facts.json come from different commits")
    return series


def require_full_canvas() -> None:
    """Text is laid out on a canvas of the output size and wraps on a smaller
    one, so every render, review copies included, uses the full canvas."""
    if (config.pixel_width, config.pixel_height) != (1920, 1080):
        raise SystemExit("render at 1920 by 1080; a smaller canvas wraps the text")


def T(string: str, font: str, size: float, color: str, weight: str = "NORMAL") -> Text:
    """Text set at four times its size and scaled down, which keeps the
    spacing of small type even."""
    require_full_canvas()
    text = Text(string, font=font, weight=weight, font_size=4 * size, color=color)
    text.scale(0.25)
    return text


def check_layout(*mobjects: VMobject) -> None:
    """Stop the render if anything leaves the safe area of the frame."""
    for mobject in mobjects:
        for member in mobject.family_members_with_points():
            x, y, _ = member.get_center()
            if (
                abs(x) + member.width / 2 > SAFE_X
                or abs(y) + member.height / 2 > SAFE_Y
            ):
                raise SystemExit("a film element leaves the safe area of the frame")


def heading(title: str, *subtitles: str) -> tuple[Text, VGroup]:
    head = T(title, SANS, 34, INK, "BOLD")
    head.move_to((OX, HEAD_Y, 0), aligned_edge=LEFT)
    subs = VGroup()
    for row, subtitle in enumerate(subtitles):
        sub = T(subtitle, SANS, 17, INK2)
        sub.move_to((OX, SUB_Y - SUB_STEP * row, 0), aligned_edge=LEFT)
        subs.add(sub)
    return head, subs


def check_mark(x: float, y: float) -> VMobject:
    mark = VMobject(stroke_color=GOOD, stroke_width=7)
    mark.set_points_as_corners([(-0.13, 0.0, 0), (-0.03, -0.11, 0), (0.15, 0.13, 0)])
    mark.move_to((x, y, 0))
    return mark


def strip_panel() -> RoundedRectangle:
    panel = RoundedRectangle(
        corner_radius=0.12,
        width=W + 0.5,
        height=0.98,
        fill_color=PANEL,
        fill_opacity=1,
        stroke_width=0,
    )
    panel.move_to((OX + W / 2, STRIP_Y, 0))
    return panel


class Chart:
    """A plot with a log-scaled sample-size axis and a linear value axis."""

    def __init__(self, n_min: int, n_max: int, y_max: float) -> None:
        self.x0, self.x1, self.y_max = math.log2(n_min), math.log2(n_max), y_max
        steps = {
            min(n_max, max(n_min, round(
                2 ** (self.x0 + (self.x1 - self.x0) * i / (SWEEP_STEPS - 1))
            )))
            for i in range(SWEEP_STEPS)
        }
        self.sizes = sorted(steps)

    def point(self, n: float, value: float) -> tuple[float, float, float]:
        x = OX + (math.log2(n) - self.x0) / (self.x1 - self.x0) * W
        return (x, OY + value / self.y_max * H, 0.0)

    def frame(self, y_ticks: list[tuple[float, str]], n_ticks: list[int]) -> VGroup:
        n_min, n_max = 2 ** self.x0, 2 ** self.x1
        frame = VGroup()
        for value, _label in y_ticks:
            if value > 0:
                frame.add(Line(self.point(n_min, value), self.point(n_max, value),
                               color=GRID, stroke_width=1.5))
        frame.add(Line(self.point(n_min, 0), self.point(n_max, 0),
                       color=AXIS, stroke_width=3))
        for value, label in y_ticks:
            tick = T(label, MONO, 13, INK2)
            tick.move_to(self.point(n_min, value), aligned_edge=RIGHT)
            tick.shift(LEFT * 0.14)
            frame.add(tick)
        for n in n_ticks:
            x = self.point(n, 0)[0]
            frame.add(Line((x, OY, 0), (x, OY - 0.09, 0), color=AXIS, stroke_width=3))
            tick = T(f"{n:,}", MONO, 13, INK2)
            tick.move_to((x, OY - 0.30, 0))
            frame.add(tick)
        title = T("observations seen (n)", SANS, 14, INK2)
        title.move_to((OX + W / 2, OY - 0.64, 0))
        frame.add(title)
        return frame

    def curve(self, values: dict[int, float], tracker: ValueTracker, color: str,
              width: float, ceiling: float | None = None) -> VMobject:
        points = [
            (math.log2(n), self.point(n, values[n]))
            for n in self.sizes
            if ceiling is None or values[n] <= ceiling
        ]

        def build() -> VMobject:
            limit = tracker.get_value() + 1e-9
            shown = [point for x, point in points if x <= limit]
            path = VMobject(stroke_color=color, stroke_width=width)
            if len(shown) >= 2:
                path.set_points_as_corners(shown)
            return path

        return always_redraw(build)

    def size_at(self, tracker: ValueTracker) -> int:
        limit = tracker.get_value() + 1e-9
        return max(n for n in self.sizes if math.log2(n) <= limit)


def readout(n: int, rows: list[tuple[str, str, str, float]], left: float, top: float,
            name_width: float) -> VGroup:
    """The running sample size and one legend row per series."""
    right = left + 0.53 + name_width + 1.0
    group = VGroup()
    size = T(f"n = {n:,}", MONO, 21, INK)
    size.move_to((right, top, 0), aligned_edge=RIGHT)
    group.add(size)
    for row, (color, name, value, stroke) in enumerate(rows):
        y = top - 0.46 - 0.36 * row
        group.add(Line((left, y, 0), (left + 0.4, y, 0), color=color,
                       stroke_width=stroke))
        label = T(name, SANS, 17, INK)
        label.move_to((left + 0.53, y, 0), aligned_edge=LEFT)
        number = T(value, MONO, 17, INK)
        number.move_to((right, y, 0), aligned_edge=RIGHT)
        group.add(label, number)
    return group


def name_width(*names: str) -> float:
    return max(T(name, SANS, 17, INK).width for name in names)


def percent(share: float) -> str:
    return f"{100 * share:.0f}%"


# Shot 1: the problem.

def problem_shot(tracker: ValueTracker, series: dict) -> dict:
    first, horizon = TEXTBOOK["first_look"], int(REPLAY["horizon"].replace(",", ""))
    chart = Chart(first, horizon, 0.40)
    at_look = {n: share for n, share, _ in series["looks"]}
    so_far = {n: share for n, _, share in series["looks"]}

    head, subs = heading(
        "A 95% bound is built for one look.",
        f"A textbook {TEXTBOOK['confidence']} confidence bound on a model's error, "
        f"replayed on {REPLAY['streams']} data streams.",
        "Each new observation is one more chance for it to be wrong.",
    )
    frame = chart.frame(
        [(0.0, "0%"), (0.1, "10%"), (0.2, "20%"), (0.3, "30%"), (0.4, "40%")],
        [256, 512, 1024, 2048, 4096],
    )
    names = ("wrong at some look so far", "wrong at this look")
    width = name_width(*names)

    def build_readout() -> VGroup:
        n = chart.size_at(tracker)
        return readout(
            n,
            [(LOOKS_C, names[0], percent(so_far[n]), 7),
             (INK2, names[1], percent(at_look[n]), 4)],
            OX + 0.25, OY + H - 0.30, width,
        )

    panel = strip_panel()
    once = T(
        f"One look, at n = {REPLAY['horizon']}: wrong on "
        f"{TEXTBOOK['percent_wrong_at_horizon']}% of streams.",
        SANS, 16, INK,
    )
    once.move_to((OX + 0.12, STRIP_ROW_1, 0), aligned_edge=LEFT)
    every = T(
        f"Every look from n = {first}: wrong at least once on "
        f"{TEXTBOOK['percent_wrong_at_some_look']}%.",
        SANS, 16, INK,
    )
    every.move_to((OX + W, STRIP_ROW_1, 0), aligned_edge=RIGHT)
    caption = T(
        "Bound: observed error plus 1.645 standard errors (normal approximation), "
        "for one forecasting model on rows resampled from UCI occupancy predictions.",
        SANS, 12.5, INK2,
    )
    caption.move_to((OX + 0.12, STRIP_ROW_2, 0), aligned_edge=LEFT)
    strip = VGroup(panel, once, every, caption)

    check_layout(head, subs, frame, strip)
    return {
        "chart": chart,
        "head": head,
        "subs": subs,
        "frame": frame,
        "curves": [chart.curve(at_look, tracker, INK2, 4),
                   chart.curve(so_far, tracker, LOOKS_C, 7)],
        "readout": always_redraw(build_readout),
        "strip": strip,
    }


# Shot 2: the answer.  The poster is this shot's last frame.

def answer_shot(tracker: ValueTracker, series: dict) -> dict:
    horizon = int(REPLAY["horizon"].replace(",", ""))
    chart = Chart(32, horizon, 1.0)
    bound = {n: value for n, value, _ in series["shown"]}
    truth = {n: value for n, _, value in series["shown"]}

    head, subs = heading(
        "One bound. Every sample size.",
        "Pick the better of two forecasting models after every observation.",
        "With probability at least 95%, its true error stays under the bound "
        "at every n at once.",
    )
    frame = chart.frame(
        [(0.0, "0.00"), (0.25, "0.25"), (0.5, "0.50"), (0.75, "0.75"), (1.0, "1.00")],
        [64, 256, 1024, 4096],
    )
    names = ("upper bound", "true error")
    width = name_width(*names)
    left = OX + W - 0.05 - (0.53 + width + 1.0)

    def build_readout() -> VGroup:
        n = chart.size_at(tracker)
        return readout(
            n,
            [(BOUND_C, names[0], f"{bound[n]:.3f}", 7),
             (TRUTH_C, names[1], f"{truth[n]:.3f}", 5)],
            left, OY + H - 0.30, width,
        )

    tally_text = T(
        f"Same {REPLAY['streams']} streams, every n from "
        f"{REPLAY['theorem_bound']['first_look']} to {REPLAY['horizon']}: wrong on "
        f"{REPLAY['theorem_bound']['streams_wrong_at_some_look']}.",
        SANS, 17, INK,
    )
    tally_text.move_to((OX + W - 0.05, OY + H - 1.50, 0), aligned_edge=RIGHT)
    tally = VGroup(
        check_mark(tally_text.get_left()[0] - 0.30, tally_text.get_center()[1]),
        tally_text,
    )

    panel = strip_panel()
    name = T(THEOREM["name"], MONO, 16, INK)
    name.move_to((OX + 0.45, STRIP_ROW_1, 0), aligned_edge=LEFT)
    checked = T("theorem checked by Lean 4", SANS, 16, INK)
    checked.move_to((OX + W, STRIP_ROW_1, 0), aligned_edge=RIGHT)
    caption = T(
        f"Curve: the theorem's formula on one stream of {REPLAY['horizon']} rows "
        f"resampled from UCI occupancy predictions, delta = {REPLAY['delta']}.",
        SANS, 12.5, INK2,
    )
    caption.move_to((OX + 0.45, STRIP_ROW_2, 0), aligned_edge=LEFT)
    strip = VGroup(panel, check_mark(OX + 0.12, STRIP_ROW_1), name, checked, caption)

    check_layout(head, subs, frame, tally, strip)
    return {
        "chart": chart,
        "head": head,
        "subs": subs,
        "frame": frame,
        "curves": [chart.curve(truth, tracker, TRUTH_C, 5),
                   chart.curve(bound, tracker, BOUND_C, 7, ceiling=1.0)],
        "readout": always_redraw(build_readout),
        "tally": tally,
        "strip": strip,
    }


# Shot 3: the proof.

# Statement line, or first and last line of a block, and the reading beside it.
NOTES = (
    ((1, 1), "any distribution of the data"),
    ((8, 8), "one bad event, probability ≤ delta"),
    ((9, 9), "outside it: every n ≥ 2"),
    ((10, 12), "and every posterior"),
    ((13, 13), "true error is below"),
    ((14, 23), "the bound from the chart"),
)


def statement_lines(lines: list[str], left: float, top: float) -> VGroup:
    """The Lean statement as one group of glyphs per line."""
    require_full_canvas()
    block = Text(
        "\n".join(lines),
        font=MONO,
        font_size=4 * CODE_SIZE,
        line_spacing=CODE_LINE_SPACING,
        color=INK2,
    )
    block.scale(0.25)
    block.move_to((left, top, 0), aligned_edge=UP + LEFT)
    counts = [sum(1 for char in line if not char.isspace()) for line in lines]
    if len(block.submobjects) != sum(counts):
        raise SystemExit("the statement did not render one glyph per character")
    groups, start = VGroup(), 0
    for count in counts:
        groups.add(VGroup(*block.submobjects[start:start + count]))
        start += count
    return groups


def proof_shot() -> dict:
    statement = THEOREM["statement"]
    expected = {
        1: "(mu : Measure Z)",
        8: "≤ ENNReal.ofReal delta",
        9: "2 ≤ n",
        10: "∀ posterior",
        13: "∂posterior) <",
        23: "/ (n : ℝ)",
    }
    if len(statement) != 24 or any(
        fragment not in statement[line] for line, fragment in expected.items()
    ):
        raise SystemExit("the statement moved; reset NOTES in the film source")

    head = T("The guarantee is a theorem. Lean 4 checked the proof.", SANS, 34, INK,
             "BOLD")
    head.move_to((OX, HEAD_Y, 0), aligned_edge=LEFT)
    path = T(THEOREM["file"], MONO, 13, INK2)
    path.move_to((OX, SUB_Y + 0.04, 0), aligned_edge=LEFT)

    lines = statement_lines(statement, OX, SUB_Y - 0.30)
    first_y, last_y = lines[0].get_center()[1], lines[-1].get_center()[1]

    def row_y(row: float) -> float:
        return first_y + (last_y - first_y) * row / (len(statement) - 1)

    note_x = max(line.get_right()[0] for line in lines) + 0.55
    notes = []
    for (start, end), reading in NOTES:
        y = row_y((start + end) / 2)
        text = T(reading, SANS, 15, INK)
        text.move_to((note_x, y, 0), aligned_edge=LEFT)
        block = VGroup(*lines[start:end + 1])
        rule_x = block.get_right()[0] + 0.2
        rule = VGroup(Line((rule_x, y, 0), (note_x - 0.12, y, 0), color=AXIS,
                           stroke_width=2.5))
        if end > start:
            rule.add(Line((rule_x, row_y(start) + 0.08, 0),
                          (rule_x, row_y(end) - 0.08, 0), color=AXIS,
                          stroke_width=2.5))
        notes.append((block, VGroup(rule, text)))

    panel = strip_panel()
    command = T(f"#print axioms {THEOREM['name']}", MONO, 14, INK2)
    command.move_to((OX + 0.45, STRIP_ROW_1, 0), aligned_edge=LEFT)
    report = T(f"depends on axioms: [{', '.join(FACTS['axioms'])}]", MONO, 14, INK)
    report.move_to((OX + 0.45, STRIP_ROW_2 + 0.05, 0), aligned_edge=LEFT)
    standard = T("Lean's three standard axioms. Nothing added.", SANS, 16, INK)
    standard.move_to((OX + W, STRIP_ROW_1, 0), aligned_edge=RIGHT)
    strip = VGroup(panel, check_mark(OX + 0.12, STRIP_ROW_1), command, report, standard)

    check_layout(head, path, lines, strip, *[note for _lines, note in notes])
    return {"head": head, "path": path, "lines": lines, "notes": notes, "strip": strip}


# Shot 4: the close.

def close_shot() -> VGroup:
    name = T("FormalSLT", SANS, 64, INK, "BOLD")
    name.move_to((0, 1.0, 0))
    line = T("Statistical learning theory, checked in Lean 4.", SANS, 24, INK)
    line.move_to((0, -0.05, 0))
    count = T(
        f"{FACTS['library']['theorems_and_lemmas']} theorems and lemmas at commit "
        f"{FACTS['short_commit']}",
        SANS, 17, INK2,
    )
    count.move_to((0, -0.62, 0))
    link = T("github.com/Robby955/FormalSLT", MONO, 18, INK)
    link.move_to((0, -1.55, 0))
    group = VGroup(name, line, count, link)
    check_layout(group)
    return group


class FormalSLTOverview(Scene):
    def leave(self, seconds: float) -> None:
        for mobject in self.mobjects:
            mobject.clear_updaters()
        self.play(*[FadeOut(mobject) for mobject in self.mobjects], run_time=seconds)
        self.clear()

    def sweep(self, shot: dict, tracker: ValueTracker, timing: dict) -> None:
        self.play(FadeIn(shot["head"], shift=UP * 0.1), run_time=timing["head"])
        self.play(FadeIn(shot["subs"]), FadeIn(shot["frame"]), run_time=timing["frame"])
        self.add(*shot["curves"], shot["readout"])
        self.play(tracker.animate.set_value(shot["chart"].x1),
                  run_time=timing["sweep"], rate_func=linear)
        self.wait(timing["pause"])

    def construct(self) -> None:
        series = load_series()

        tracker = ValueTracker(math.log2(TEXTBOOK["first_look"]))
        shot = problem_shot(tracker, series)
        self.sweep(shot, tracker, PROBLEM)
        self.play(FadeIn(shot["strip"], shift=UP * 0.1), run_time=PROBLEM["strip"])
        self.wait(PROBLEM["hold"])
        self.leave(PROBLEM["out"])

        tracker = ValueTracker(math.log2(32))
        shot = answer_shot(tracker, series)
        self.sweep(shot, tracker, ANSWER)
        self.play(FadeIn(shot["tally"]), run_time=ANSWER["tally"])
        self.play(FadeIn(shot["strip"], shift=UP * 0.1), run_time=ANSWER["strip"])
        self.wait(ANSWER["hold"])
        self.leave(ANSWER["out"])

        shot = proof_shot()
        self.play(FadeIn(shot["head"], shift=UP * 0.1), run_time=PROOF["head"])
        self.play(FadeIn(shot["path"]), FadeIn(shot["lines"]), run_time=PROOF["code"])
        self.wait(PROOF["pause"])
        for lines, note in shot["notes"]:
            self.play(lines.animate.set_color(INK), FadeIn(note),
                      run_time=PROOF["note"])
            self.wait(PROOF["read"])
        self.play(FadeIn(shot["strip"], shift=UP * 0.1), run_time=PROOF["strip"])
        self.wait(PROOF["hold"])
        self.leave(PROOF["out"])

        self.play(FadeIn(close_shot()), run_time=CLOSE["in"])
        self.wait(CLOSE["hold"])


class FormalSLTPoster(Scene):
    def construct(self) -> None:
        tracker = ValueTracker(math.log2(int(REPLAY["horizon"].replace(",", ""))))
        shot = answer_shot(tracker, load_series())
        self.add(shot["head"], shot["subs"], shot["frame"], *shot["curves"],
                 shot["readout"], shot["tally"], shot["strip"])
