#!/usr/bin/env python3
"""FormalSLT overview film: what the library is, why, and one example.

Five silent shots in plain words, about 38 seconds in all.

1. What it is: proofs about machine learning, checked by a computer.
2. Why: a promise about a model rests on a proof that few people check.
3. How: the proof is written in Lean, which checks every step.
4. One example: a ceiling on a model's error that holds at every step.
5. The goal, the size of the library, and the link.

Every number comes from ``facts.json``.  The curves come from the series
file written by ``extract_facts.py --series``.  No measured number is typed
into this file.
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
CARD_W, CARD_H, CARD_GAP, CARD_Y = 3.7, 1.9, 0.65, 0.95

# Seconds, in playing order.  TRANSCRIPT.md and the caption track follow these.
TIMINGS = {
    "intro": {"name": 0.6, "lines": 0.7, "hold": 4.0, "out": 0.5},
    "why": {"head": 0.5, "card_1": 0.5, "read_1": 1.0, "card_2": 0.5, "read_2": 0.7,
            "card_3": 0.5, "read_3": 0.9, "line": 0.5, "hold": 2.6},
    "how": {"clear": 0.4, "swap": 0.6, "read": 1.0, "line": 0.5, "hold": 3.2,
            "out": 0.5},
    "example": {"head": 0.5, "frame": 0.7, "sweep": 5.0, "pause": 0.3, "usual": 0.5,
                "read": 0.9, "proved": 0.5, "strip": 0.6, "hold": 2.8, "out": 0.5},
    "goal": {"in": 0.7, "hold": 5.5},
}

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


def level(text: Text, string: str, font: str, size: float,
          weight: str = "NORMAL") -> Text:
    """Shift a text so that its baseline, not the middle of its outline, sits
    where it was placed.  Texts in a row then line up whatever letters they
    hold."""
    reference = T("Hg" + string, font, size, INK, weight)
    glyphs = VGroup(*reference.submobjects[2:])
    text.shift(UP * (glyphs.get_center()[1] - reference.get_center()[1]))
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

    def frame(self, y_ticks: list[tuple[float, str]], n_ticks: list[int],
              axis_title: str) -> VGroup:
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
        title = T(axis_title, SANS, 14, INK2)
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


# Shot 1: what it is.  The poster is this shot's last frame.

def intro_shot() -> dict:
    name = T("FormalSLT", SANS, 64, INK, "BOLD")
    name.move_to((0, 1.3, 0))
    lines = VGroup(
        T("Mathematical proofs about machine learning,", SANS, 28, INK),
        T("checked step by step by a computer.", SANS, 28, INK),
        T("An open-source library written in Lean 4.", SANS, 18, INK2),
    )
    for line, y in zip(lines, (0.12, -0.48, -1.45)):
        line.move_to((0, y, 0))
    check_layout(name, lines)
    return {"name": name, "lines": lines}


# Shots 2 and 3: why, and how.  Three cards; the third changes between shots.

def card_x(index: int) -> float:
    return OX + CARD_W / 2 + index * (CARD_W + CARD_GAP)


def card(index: int, tag: str) -> VGroup:
    box = RoundedRectangle(
        corner_radius=0.12,
        width=CARD_W,
        height=CARD_H,
        fill_color=PANEL,
        fill_opacity=1,
        stroke_width=0,
    )
    box.move_to((card_x(index), CARD_Y, 0))
    label = T(tag, SANS, 15, INK2)
    label.move_to((card_x(index) - CARD_W / 2 + 0.28, CARD_Y + CARD_H / 2 - 0.36, 0),
                  aligned_edge=LEFT)
    return VGroup(box, level(label, tag, SANS, 15))


def card_text(index: int, lines: tuple[str, ...], foot: str = "",
              checked: bool = False) -> VGroup:
    left = card_x(index) - CARD_W / 2 + 0.28
    group = VGroup()
    for row, line in enumerate(lines):
        text = T(line, SANS, 21, INK)
        text.move_to((left, CARD_Y + 0.18 - 0.42 * row, 0), aligned_edge=LEFT)
        group.add(level(text, line, SANS, 21))
    if foot:
        offset = 0.42 if checked else 0.0
        text = T(foot, SANS, 16, INK if checked else INK2)
        text.move_to((left + offset, CARD_Y - CARD_H / 2 + 0.36, 0), aligned_edge=LEFT)
        group.add(level(text, foot, SANS, 16))
        if checked:
            group.add(check_mark(left + 0.15, CARD_Y - CARD_H / 2 + 0.36))
    return group


def card_arrow(index: int) -> VGroup:
    """A chevron in the gap after card ``index``."""
    x = card_x(index) + CARD_W / 2 + CARD_GAP / 2
    return VGroup(
        Line((x - 0.17, CARD_Y, 0), (x + 0.17, CARD_Y, 0), color=INK2, stroke_width=3),
        Line((x + 0.05, CARD_Y + 0.12, 0), (x + 0.17, CARD_Y, 0), color=INK2,
             stroke_width=3),
        Line((x + 0.05, CARD_Y - 0.12, 0), (x + 0.17, CARD_Y, 0), color=INK2,
             stroke_width=3),
    )


def bottom_lines(*lines: str) -> VGroup:
    group = VGroup()
    for row, line in enumerate(lines):
        text = T(line, SANS, 24, INK)
        text.move_to((OX, -1.05 - 0.52 * row, 0), aligned_edge=LEFT)
        group.add(text)
    return group


def cards_shot() -> dict:
    why_head, _ = heading("A model's promise is only as good as its proof.")
    how_head, _ = heading("FormalSLT has a computer check the proof.")
    shot = {
        "why_head": why_head,
        "how_head": how_head,
        "cards": [
            VGroup(card(0, "a promise"),
                   card_text(0, ("“This model is wrong", "at most 10% of the time.”"))),
            VGroup(card_arrow(0), card(1, "rests on"),
                   card_text(1, ("a mathematical theorem",))),
            VGroup(card_arrow(1), card(2, "which rests on")),
        ],
        "paper": card_text(2, ("a long proof on paper",),
                           foot="few people check every line"),
        "lean": card_text(2, ("a proof written in Lean",),
                          foot="every step machine-checked", checked=True),
        "why_line": bottom_lines(
            "If one step of that proof is wrong, the promise has nothing behind it.",
        ),
        "how_line": bottom_lines(
            "Lean accepts a proof only when every single step follows.",
            "FormalSLT is a growing library of proofs checked this way.",
        ),
    }
    check_layout(why_head, how_head, *shot["cards"], shot["paper"], shot["lean"],
                 shot["why_line"], shot["how_line"])
    return shot


# Shot 4: one example.

def example_shot(tracker: ValueTracker, series: dict) -> dict:
    horizon = int(REPLAY["horizon"].replace(",", ""))
    chart = Chart(32, horizon, 1.0)
    bound = {n: value for n, value, _ in series["shown"]}
    truth = {n: value for n, _, value in series["shown"]}

    head, subs = heading(
        "One example: watching a model as data arrives.",
        "Two forecasting models are scored on each new data point, and the better "
        "one is picked every time.",
        "FormalSLT proves a ceiling that the picked model's real error stays under, "
        "at every step at once.",
    )
    frame = chart.frame(
        [(0.0, "0.00"), (0.25, "0.25"), (0.5, "0.50"), (0.75, "0.75"), (1.0, "1.00")],
        [64, 256, 1024, 4096],
        "data points seen",
    )
    names = ("proved ceiling", "real error")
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

    right = OX + W - 0.05
    usual = T(
        f"The usual {TEXTBOOK['confidence']} method, rechecked at every step: wrong "
        f"on {TEXTBOOK['percent_wrong_at_some_look']}% of {REPLAY['streams']} replays.",
        SANS, 17, INK2,
    )
    usual.move_to((right, OY + H - 1.50, 0), aligned_edge=RIGHT)
    proved_text = T(
        f"The ceiling proved in FormalSLT: wrong on "
        f"{REPLAY['theorem_bound']['streams_wrong_at_some_look']} of "
        f"{REPLAY['streams']}.",
        SANS, 17, INK,
    )
    proved_text.move_to((right, OY + H - 1.92, 0), aligned_edge=RIGHT)
    proved = VGroup(
        check_mark(proved_text.get_left()[0] - 0.30, proved_text.get_center()[1]),
        proved_text,
    )

    panel = strip_panel()
    name = T(THEOREM["name"], MONO, 16, INK)
    name.move_to((OX + 0.45, STRIP_ROW_1, 0), aligned_edge=LEFT)
    checked = T("theorem checked by Lean 4", SANS, 16, INK)
    checked.move_to((OX + W, STRIP_ROW_1, 0), aligned_edge=RIGHT)
    caption = T(
        f"Curve: the theorem's formula on one stream resampled from UCI occupancy "
        f"predictions, delta = {REPLAY['delta']}. Usual method: error + 1.645 "
        f"standard errors.",
        SANS, 12.5, INK2,
    )
    caption.move_to((OX + 0.45, STRIP_ROW_2, 0), aligned_edge=LEFT)
    strip = VGroup(panel, check_mark(OX + 0.12, STRIP_ROW_1), name, checked, caption)

    check_layout(head, subs, frame, usual, proved, strip)
    return {
        "chart": chart,
        "head": head,
        "subs": subs,
        "frame": frame,
        "curves": [chart.curve(truth, tracker, TRUTH_C, 5),
                   chart.curve(bound, tracker, BOUND_C, 7, ceiling=1.0)],
        "readout": always_redraw(build_readout),
        "usual": usual,
        "proved": proved,
        "strip": strip,
    }


# Shot 5: the goal.

def goal_shot() -> VGroup:
    head, _ = heading("The goal: learning guarantees anyone can verify.")
    lines = VGroup(
        T("One checked foundation for the mathematics of learning,", SANS, 26, INK),
        T("where results can be combined, reused and extended.", SANS, 26, INK),
        T(
            f"{FACTS['library']['theorems_and_lemmas']} checked theorems so far, on "
            "generalization, model selection,",
            SANS, 19, INK2,
        ),
        T("monitoring over time and dependent data.", SANS, 19, INK2),
        T("Open source under the MIT license. Built on Lean 4 and Mathlib.", SANS, 19,
          INK2),
    )
    for line, y in zip(lines, (1.55, 0.98, -0.02, -0.44, -1.12)):
        line.move_to((OX, y, 0), aligned_edge=LEFT)
    link = T("github.com/Robby955/FormalSLT", MONO, 22, INK)
    link.move_to((OX, -2.25, 0), aligned_edge=LEFT)
    group = VGroup(head, lines, link)
    check_layout(group)
    return group


class FormalSLTOverview(Scene):
    def leave(self, seconds: float) -> None:
        for mobject in self.mobjects:
            mobject.clear_updaters()
        self.play(*[FadeOut(mobject) for mobject in self.mobjects], run_time=seconds)
        self.clear()

    def construct(self) -> None:
        series = load_series()

        timing = TIMINGS["intro"]
        shot = intro_shot()
        self.play(FadeIn(shot["name"], shift=UP * 0.1), run_time=timing["name"])
        self.play(FadeIn(shot["lines"]), run_time=timing["lines"])
        self.wait(timing["hold"])
        self.leave(timing["out"])

        timing = TIMINGS["why"]
        shot = cards_shot()
        self.play(FadeIn(shot["why_head"], shift=UP * 0.1), run_time=timing["head"])
        self.play(FadeIn(shot["cards"][0]), run_time=timing["card_1"])
        self.wait(timing["read_1"])
        self.play(FadeIn(shot["cards"][1]), run_time=timing["card_2"])
        self.wait(timing["read_2"])
        self.play(FadeIn(shot["cards"][2]), FadeIn(shot["paper"]),
                  run_time=timing["card_3"])
        self.wait(timing["read_3"])
        self.play(FadeIn(shot["why_line"]), run_time=timing["line"])
        self.wait(timing["hold"])

        timing = TIMINGS["how"]
        self.play(FadeOut(shot["why_head"]), FadeOut(shot["why_line"]),
                  FadeOut(shot["paper"]), run_time=timing["clear"])
        self.play(FadeIn(shot["how_head"]), FadeIn(shot["lean"]),
                  run_time=timing["swap"])
        self.wait(timing["read"])
        self.play(FadeIn(shot["how_line"]), run_time=timing["line"])
        self.wait(timing["hold"])
        self.leave(timing["out"])

        timing = TIMINGS["example"]
        tracker = ValueTracker(math.log2(32))
        shot = example_shot(tracker, series)
        self.play(FadeIn(shot["head"], shift=UP * 0.1), run_time=timing["head"])
        self.play(FadeIn(shot["subs"]), FadeIn(shot["frame"]), run_time=timing["frame"])
        self.add(*shot["curves"], shot["readout"])
        self.play(tracker.animate.set_value(shot["chart"].x1),
                  run_time=timing["sweep"], rate_func=linear)
        self.wait(timing["pause"])
        self.play(FadeIn(shot["usual"]), run_time=timing["usual"])
        self.wait(timing["read"])
        self.play(FadeIn(shot["proved"]), run_time=timing["proved"])
        self.play(FadeIn(shot["strip"], shift=UP * 0.1), run_time=timing["strip"])
        self.wait(timing["hold"])
        self.leave(timing["out"])

        timing = TIMINGS["goal"]
        self.play(FadeIn(goal_shot()), run_time=timing["in"])
        self.wait(timing["hold"])


class FormalSLTPoster(Scene):
    def construct(self) -> None:
        shot = intro_shot()
        self.add(shot["name"], shot["lines"])
