"""Synthetic, offline coverage of the experimental model admission rule."""
import itertools
from dataclasses import replace
from pathlib import Path
import subprocess
import sys
import unittest

from tools.release_admission import (
    ModelGate, ModelSubject, Observation, Snapshot, admit_model,
)


SOURCE = "a" * 40
RELEASE = Snapshot(SOURCE, SOURCE, SOURCE, SOURCE, True, True, True, True, True, True)
TARGET = ModelSubject("example/unit", "b" * 40, "adapter", "a/model.bin", "c" * 64)
OBSERVED = tuple(Observation(g, TARGET, True) for g in ModelGate)


class ModelReleaseTests(unittest.TestCase):
    def test_full_boolean_matrix(self):
        self.assertEqual(len(ModelGate), 7)
        accepted = 0
        for values in itertools.product((False, True), repeat=len(ModelGate)):
            observations = tuple(replace(o, passed=v) for o, v in zip(OBSERVED, values))
            decision = admit_model(RELEASE, TARGET, observations)
            self.assertEqual(decision.eligible, all(values), values)
            accepted += int(decision.eligible)
        self.assertEqual(accepted, 1)
        self.assertEqual(admit_model(RELEASE, TARGET, OBSERVED[::-1]).status,
                         "ELIGIBLE_NOT_DEPLOYED")

    def test_missing_duplicate_unknown_or_truthy_never_passes(self):
        for i, observation in enumerate(OBSERVED):
            rest = OBSERVED[:i] + OBSERVED[i + 1:]
            for bad in (rest, rest + rest[:1], OBSERVED + (observation,), None,
                        rest + (None,), rest + (replace(observation, gate="unknown"),)):
                self.assertEqual(admit_model(RELEASE, TARGET, bad).status, "HOLD")
            for truthy in (1, "true", None, [True]):
                bad = rest + (replace(observation, passed=truthy),)
                self.assertFalse(admit_model(RELEASE, TARGET, bad).eligible)

    def test_no_cross_subject_or_variant_transfer(self):
        for field, value in (
            ("asset", "example/another"), ("revision", "a" * 40),
            ("form", "merged"), ("form", "quantized"),
            ("path", "b/model.bin"), ("sha256", "d" * 64),
        ):
            other = replace(TARGET, **{field: value})
            for i, obs in enumerate(OBSERVED):
                rows = OBSERVED[:i] + (replace(obs, subject=other),) + OBSERVED[i + 1:]
                decision = admit_model(RELEASE, TARGET, rows)
                self.assertIn(f"{obs.gate.name}_SUBJECT_MISMATCH", decision.holds)
                self.assertFalse(decision.eligible)

    def test_matching_but_malformed_does_not_pass(self):
        for field, value in (
            ("asset", ""), ("revision", "0" * 40), ("revision", "main"),
            ("sha256", "a" * 40), ("sha256", "0" * 64), ("form", "unspecified"),
            ("path", "../model.bin"), ("path", "/model.bin"), ("path", None),
        ):
            target = replace(TARGET, **{field: value})
            rows = tuple(replace(o, subject=target) for o in OBSERVED)
            self.assertFalse(admit_model(RELEASE, target, rows).eligible)

    def test_evaluation_cannot_replace_executed_source(self):
        rows = tuple(o for o in OBSERVED if o.gate is not ModelGate.SOURCE_MATCHED)
        extra = Observation(ModelGate.INDEPENDENT_EVAL, TARGET, True)
        self.assertIn("DUPLICATE_OBSERVATION", admit_model(RELEASE, TARGET, rows + (extra,)).holds)

    def test_model_checks_cannot_override_generic_release_holds(self):
        for field in ("required_ci_green", "signature_verified", "evidence_fresh",
                      "runtime_healthy", "owner_approved", "maintenance_open"):
            snapshot = replace(RELEASE, **{field: False})
            self.assertFalse(admit_model(snapshot, TARGET, OBSERVED).eligible)
        for field in ("source_sha", "checked_sha", "published_sha", "runtime_sha"):
            snapshot = replace(RELEASE, **{field: "e" * 40})
            self.assertFalse(admit_model(snapshot, TARGET, OBSERVED).eligible)
        zero = "0" * 40
        snapshot = replace(RELEASE, source_sha=zero, checked_sha=zero,
                           published_sha=zero, runtime_sha=zero)
        self.assertFalse(admit_model(snapshot, TARGET, OBSERVED).eligible)

    def test_optimized_oracle(self):
        if __debug__:
            subprocess.run(
                [sys.executable, "-O", "-m", "unittest", "discover", "-s", "tests",
                 "-p", Path(__file__).name],
                cwd=Path(__file__).resolve().parents[1], check=True, timeout=30,
            )
