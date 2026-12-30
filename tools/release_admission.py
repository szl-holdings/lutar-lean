"""Offline release-admission decision oracle for Lean ReleaseAdmissionWitness.

This is a conservative spec mirror, not a GitHub/HF readback or production
deployment authority. An external collector must authenticate API responses,
signature verification, run head and immutable source identity.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from math import isfinite
import re

_SHA = re.compile(r"[0-9a-f]{40}\Z", re.ASCII)


@dataclass(frozen=True)
class Snapshot:
    source_sha: str
    checked_sha: str | None
    published_sha: str | None
    runtime_sha: str | None
    required_ci_green: bool
    signature_verified: bool
    evidence_fresh: bool
    runtime_healthy: bool
    owner_approved: bool
    maintenance_open: bool


@dataclass(frozen=True)
class Decision:
    status: str
    holds: tuple[str, ...]

    @property
    def eligible(self) -> bool:
        return self.status == "ELIGIBLE_NOT_DEPLOYED"


def _valid_sha(sha: object) -> bool:
    return isinstance(sha, str) and _SHA.fullmatch(sha) is not None


def admit(e: Snapshot) -> Decision:
    """Fail closed on missing, malformed, mismatched, or stale observations."""
    holds: list[str] = []
    if not _valid_sha(e.source_sha):
        holds.append("SOURCE_UNVERIFIED")
    if not _valid_sha(e.checked_sha) or e.checked_sha != e.source_sha:
        holds.append("CHECKED_HEAD_MISMATCH")
    if not _valid_sha(e.published_sha) or e.published_sha != e.source_sha:
        holds.append("PUBLISHER_MISMATCH")
    if not _valid_sha(e.runtime_sha) or e.runtime_sha != e.source_sha:
        holds.append("RUNTIME_SOURCE_MISMATCH")
    for value, reason in (
        (e.required_ci_green, "REQUIRED_CI_NOT_GREEN"),
        (e.signature_verified, "SIGNED_RECEIPT_MISSING"),
        (e.evidence_fresh, "EVIDENCE_EXPIRED"),
        (e.runtime_healthy, "RUNTIME_READBACK_MISSING"),
        (e.owner_approved, "OWNER_APPROVAL_MISSING"),
        (e.maintenance_open, "MAINTENANCE_WINDOW_CLOSED"),
    ):
        if value is not True:  # reject truthy values, including 1 and "true"
            holds.append(reason)
    return Decision("HOLD" if holds else "ELIGIBLE_NOT_DEPLOYED", tuple(holds))


def effective_score(e: Snapshot, lambda_score: float) -> float:
    """A positive advisory score cannot override a hard admission HOLD."""
    if (type(lambda_score) not in (float, int)
            or not isfinite(lambda_score)
            or not 0.0 <= lambda_score <= 1.0):
        raise ValueError("lambda_score must be a finite number in [0, 1]")
    return float(lambda_score) if admit(e).eligible else 0.0


# Model-specific extension of the generic oracle. All inputs are typed facts
# from an external verifier. This module never authenticates a receipt itself.
class ModelGate(Enum):
    BYTES_MATCHED = "bytesMatched"
    SOURCE_MATCHED = "sourceMatched"
    SIGNER_TRUSTED = "signerTrusted"
    RIGHTS_REVIEWED = "rightsReviewed"
    INDEPENDENT_EVAL = "independentEval"
    RESOURCE_LEASE = "resourceLease"
    RELEASE_REVIEWED = "releaseReviewed"


@dataclass(frozen=True)
class ModelSubject:
    asset: str
    revision: str
    form: str
    path: str
    sha256: str


@dataclass(frozen=True)
class Observation:
    gate: ModelGate
    subject: ModelSubject
    passed: bool


def _valid_subject(value: object) -> bool:
    if type(value) is not ModelSubject:
        return False
    fields = (value.asset, value.revision, value.form, value.path, value.sha256)
    return (
        all(type(f) is str and f and f == f.strip() and f.isprintable() for f in fields)
        and _valid_sha(value.revision) and value.revision != "0" * 40
        and re.fullmatch(r"[0-9a-f]{64}", value.sha256) is not None
        and value.sha256 != "0" * 64
        and value.form in ("adapter", "merged", "quantized", "weights", "numeric", "reference")
        and "\\" not in value.path
        and all(part not in ("", ".", "..") for part in value.path.split("/"))
    )


def admit_model(
    snapshot: Snapshot,
    target: ModelSubject,
    evidence: tuple[Observation, ...],
) -> Decision:
    """Require one independent observation per gate for this exact model.

    The caller verifies the producing run, signatures, authority, timestamps
    and scope before constructing observations. Do not pass raw card claims.
    """
    holds = list(admit(snapshot).holds)
    if snapshot.source_sha == "0" * 40:
        holds.append("SOURCE_UNVERIFIED")
    if not _valid_subject(target):
        holds.append("INVALID_MODEL_SUBJECT")
    if type(evidence) is not tuple or len(evidence) != len(ModelGate):
        return Decision("HOLD", (*holds, "INCOMPLETE_OR_EXTRA_EVIDENCE"))

    seen: set[ModelGate] = set()
    for item in evidence:
        if type(item) is not Observation or type(item.gate) is not ModelGate:
            return Decision("HOLD", (*holds, "INVALID_OBSERVATION"))
        if item.gate in seen:
            return Decision("HOLD", (*holds, "DUPLICATE_OBSERVATION"))
        seen.add(item.gate)
        if not _valid_subject(item.subject) or item.subject != target:
            holds.append(f"{item.gate.name}_SUBJECT_MISMATCH")
        if item.passed is not True:
            holds.append(f"{item.gate.name}_REQUIRED")
    return Decision("HOLD" if holds else "ELIGIBLE_NOT_DEPLOYED", tuple(holds))
