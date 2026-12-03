#!/usr/bin/env python3
"""Fast source-level checks for the FormalSLT overview film."""

from __future__ import annotations

import ast
import configparser
import hashlib
import json
import re
import unittest
from pathlib import Path


MEDIA_ROOT = Path(__file__).resolve().parent
ROOT = MEDIA_ROOT.parents[1]
FILM_SOURCE = MEDIA_ROOT / "formalslt_overview.py"
RENDER_SCRIPT = MEDIA_ROOT / "render.sh"
RECEIPT_WRITER = MEDIA_ROOT / "write_render_receipt.py"
RECEIPT = MEDIA_ROOT / "render-receipt.json"
CONFIG = MEDIA_ROOT / "manim.cfg"
CAPTIONS = MEDIA_ROOT / "delivery" / "formalslt-overview.vtt"
TRANSCRIPT = MEDIA_ROOT / "TRANSCRIPT.md"
SITE_PAGE = ROOT / "docs" / "site" / "index.html"
SITE_ASSETS = ROOT / "docs" / "site" / "assets"


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def seconds(stamp: str) -> float:
    minutes, rest = stamp.split(":")
    return 60 * int(minutes) + float(rest)


class OverviewSourceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.source = FILM_SOURCE.read_text(encoding="utf-8")
        cls.tree = ast.parse(cls.source)
        cls.facts = json.loads((MEDIA_ROOT / "facts.json").read_text(encoding="utf-8"))
        cls.replay = cls.facts["replay"]
        cls.textbook = cls.replay["textbook_bound"]

    def constant(self, name: str) -> object:
        for node in self.tree.body:
            if isinstance(node, ast.Assign) and any(
                isinstance(target, ast.Name) and target.id == name
                for target in node.targets
            ):
                return ast.literal_eval(node.value)
        raise AssertionError(f"{name} is not a module constant of the film source")

    def film_seconds(self) -> float:
        problem, answer = self.constant("PROBLEM"), self.constant("ANSWER")
        proof, close = self.constant("PROOF"), self.constant("CLOSE")
        notes = len(self.constant("NOTES"))
        per_note = proof["note"] + proof["read"]
        fixed = sum(v for k, v in proof.items() if k not in ("note", "read"))
        return (
            sum(problem.values()) + sum(answer.values())
            + fixed + notes * per_note + sum(close.values())
        )

    def test_printed_facts_are_not_typed_into_the_film(self) -> None:
        for value in (
            self.facts["library"]["theorems_and_lemmas"],
            self.facts["short_commit"],
            self.facts["theorem"]["name"],
            self.replay["streams"],
            self.replay["theorem_bound"]["shown_final"],
            *self.facts["axioms"],
        ):
            self.assertNotIn(value, self.source)

    def test_text_never_fades_through_other_text(self) -> None:
        offenders: list[int] = []
        for node in ast.walk(self.tree):
            if not isinstance(node, ast.Call):
                continue
            if not isinstance(node.func, ast.Attribute) or node.func.attr != "play":
                continue
            names = {
                child.func.id
                for child in ast.walk(node)
                if isinstance(child, ast.Call) and isinstance(child.func, ast.Name)
            }
            if {"FadeIn", "FadeOut"} <= names:
                offenders.append(node.lineno)
        self.assertEqual(offenders, [], f"split the fades at lines {offenders}")

    def test_every_render_uses_the_full_canvas(self) -> None:
        render_source = RENDER_SCRIPT.read_text(encoding="utf-8")
        resolutions = set(re.findall(r"--resolution (\S+)", render_source))
        self.assertEqual(resolutions, {"1920,1080"})
        self.assertIn("require_full_canvas()", self.source)
        self.assertIn('rm -rf -- "$MEDIA_DIR/texts"', render_source)

    def test_delivery_is_silent(self) -> None:
        render_source = RENDER_SCRIPT.read_text(encoding="utf-8")
        receipt_source = RECEIPT_WRITER.read_text(encoding="utf-8")
        self.assertIn("-map 0:v:0 -an", render_source)
        self.assertIn("must not contain an audio or other stream", receipt_source)

    def test_render_caches_stay_inside_ignored_directories(self) -> None:
        parser = configparser.ConfigParser()
        parser.read(CONFIG)
        cli = parser["CLI"]
        self.assertEqual(cli["media_dir"], "media/formalslt-overview/media")
        self.assertEqual(cli["tex_dir"], "{media_dir}/Tex")
        self.assertEqual(cli["text_dir"], "{media_dir}/texts")

    def test_captions_cover_the_film_in_order(self) -> None:
        cues = re.findall(
            r"^(\d\d:\d\d\.\d{3}) --> (\d\d:\d\d\.\d{3})$",
            CAPTIONS.read_text(encoding="utf-8"),
            flags=re.MULTILINE,
        )
        self.assertGreaterEqual(len(cues), 4)
        clock = 0.0
        for start, end in cues:
            self.assertAlmostEqual(seconds(start), clock, places=3)
            self.assertGreater(seconds(end), seconds(start))
            clock = seconds(end)
        self.assertAlmostEqual(clock, self.film_seconds(), places=3)

    def test_written_text_repeats_the_extracted_facts(self) -> None:
        streams = self.replay["streams"]
        some_look = f"{self.textbook['percent_wrong_at_some_look']}%"
        one_look = f"{self.textbook['percent_wrong_at_horizon']}%"
        count = self.facts["library"]["theorems_and_lemmas"]
        captions = CAPTIONS.read_text(encoding="utf-8")
        transcript = TRANSCRIPT.read_text(encoding="utf-8")
        site = SITE_PAGE.read_text(encoding="utf-8")
        for text in (captions, transcript):
            for value in (streams, some_look, one_look, count, *self.facts["axioms"]):
                self.assertIn(value, text)
        for value in (
            self.facts["theorem"]["name"],
            self.facts["theorem"]["file"],
            self.facts["short_commit"],
            self.textbook["streams_wrong_at_horizon"],
            self.textbook["streams_wrong_at_some_look"],
            self.replay["theorem_bound"]["shown_final"],
            self.replay["theorem_bound"]["shown_final_truth"],
        ):
            self.assertIn(value, transcript)
        for value in (streams, some_look):
            self.assertIn(value, site)
        self.assertIn(f"{round(self.film_seconds())}-second", site)

    def test_receipt_matches_the_committed_files(self) -> None:
        receipt = json.loads(RECEIPT.read_text(encoding="utf-8"))
        self.assertEqual(receipt["fact_commit"], self.facts["commit"])
        for name, entry in receipt["source"].items():
            self.assertEqual(sha256(ROOT / name), entry["sha256"], name)
        assets = {asset["role"]: asset for asset in receipt["assets"]}
        self.assertEqual(set(assets), {"main", "poster"})
        for asset in assets.values():
            self.assertEqual(sha256(ROOT / asset["path"]), asset["sha256"])
        self.assertAlmostEqual(
            float(assets["main"]["duration_seconds"]), self.film_seconds(), delta=0.1
        )
        for site_name, role in (
            ("formalslt-overview.mp4", "main"),
            ("formalslt-overview-poster.jpg", "poster"),
        ):
            self.assertEqual(sha256(SITE_ASSETS / site_name), assets[role]["sha256"])
        self.assertEqual(
            sha256(SITE_ASSETS / "formalslt-overview.vtt"), sha256(CAPTIONS)
        )


if __name__ == "__main__":
    unittest.main()
