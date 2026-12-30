# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

---

## [Unreleased]

### Added

- CPU-only F4 boundary fixture generator and saved-prediction evaluator, with exact append hypotheses, independent Kahn/DFS agreement checks, family-preserving splits, frozen synthetic provenance, strict output parsing and full scoring denominators. The fixture records unmeasured baseline headroom and supplies no model-learning or serving evidence. See `docs/F4_BOUNDARY_EXPERIMENT.md`.

### Fixed
- `Lutar/Innovations/round4/YBCHeronConvergence.lean` no longer calls the number on the tablet YBC 7289 the 2nd iterate of Heron's method from 1. The 2nd is 17/12; the 3rd, 577/408, cut to three base-60 places gives the tablet's 1;24,51,10. Two captions called 577/408 the Babylonian value; they now call it the 3rd iterate. Comments only: no statement or proof changed.
- 41 Lean files that the kernel rejected now compile. None of the 41 is imported by `Lutar.lean`, so `lake build` stayed green while they did not check. Two files that `Lutar.lean` does import, and that already compiled, are also repaired: `liu_hui_pi_converges` in `Lutar/Banach/LiuHuiPi.lean` is now a theorem rather than a declared axiom, and `madhava_arctan_remainder` in `Lutar/PACBayes/MadhavaBound.lean` is proved. Thirteen `sorry` in the repaired files become visible to the axiom census again; the gate count falls from 50 to 48 and the pin from 51 to 48. Four statements changed and none is weaker: `A5_not_forced_by_A1_A4` is restated over A1-A4 because its old form had become false, `rdpBudgetMonotone` carries its proof as a field, and two are notation changes for the current toolchain. `Lutar/PACBayes/PACBayes.lean` moved to its own namespace because it declared 14 names that `Lutar/PACBayes.lean` also declares, so the two could not be imported together. Eleven files are still rejected.
- `RefVectors` now rejects empty or unsupported v1 parity corpora before comparing values. The checker enforces the existing schema/formula, natural-number `k = 9`, nine finite nonnegative axes per vector, finite nonnegative expected results, and finite nonnegative tolerances no looser than the canonical absolute `1e-12` / relative `1e-9` limits. The original ten-vector fixture and geometric-mean calculation are unchanged. A compiler-backed fixture gate covers valid inputs, malformed corpora, tolerance inflation, and a valid-contract wrong answer in the required Lake CI job. This is operational Float-parity validation, not a theorem or model-quality claim.
- `tools/locked_formula_runtime.py` (runtime bridge for the locked-8 Lean statements) now admits only each statement's domain and raises `LockedDomainError` (a `ValueError` subclass) outside it: `replay_eq` accepts only JSON-canonical values (no NaN or infinities, tuples, or custom classes), the F4 edge helpers accept only `Nat × Nat` edges and read an edge iterable exactly once (a one-shot iterator could previously get a false "acyclic" result), and the F7/F18/F22 helpers reject bools, floats and negative values. The cycle search is now an iterative memoized DFS (no `RecursionError` on long chains, linear time). New `khipu_append_hypothesis` / `khipu_append_preserves_acyclic` mirror the Lean F4 append hypothesis, which does not require a fresh or maximal node. These are software checks; no Lean file, claim map or receipt changed.
- F4 append prose now states the Lean append hypothesis `hk : ∀ e ∈ newEdges, e.1 = k ∧ e.2 < k` exactly: every appended edge has source `k` and target `< k`, and `k` need not be fresh or maximal. Previously the `ProvedFormulas.lean` docstrings, `claims/locked-formulas.v1.json` (`f4_proves`, F4 `exact_mathematical_statement`, F4 `public_wording`) and `PROVEN_FORMULAS.md` described "a fresh max node", which is narrower than what Lean states; the two F4 notes in the unbuilt `PuriqFormulaLean.lean` are reworded the same way. Docstrings and prose only: no theorem statement, proof, declaration name, claim id, carrier list or count changed.

---

## [1.0.0] — 2026-06-09

> **Correction (2026-11-06).** This entry was copied from an estate-wide release
> template and describes things this repository does not contain. lutar-lean is a
> Lean 4 proof library with Python CI tooling: it has no server or `/api/health`
> endpoint, no container image (so no container signing or container scan
> target), no OpenTelemetry instrumentation, and no SLO or STRIDE threat-model
> documents, and no Section 889 attestation file exists in it. No `v1.0.0` tag
> exists; the repository's tags are
> `v0.1.0` and `lutar-v18.0.0`. The entry is kept as written for the record.

### Added
- Doctrine v11 compliance — kernel commit `c7c0ba17` (749 declarations / 14 axioms / 163 sorries)
- SLSA Build Level 1 provenance — honest declaration, not overclaimed
- Section 889 attestation — exactly 5 vendors assessed (Huawei, ZTE, Hytera, Hikvision, Dahua)
- DCO `Signed-off-by:` trailers on all commits per Linux Foundation DCO policy
- OpenTelemetry `traceparent` W3C header propagated end-to-end
- `/api/health` endpoint returning structured JSON with `sovereign: true`
- SBOM (CycloneDX) generated and attached to release
- Cosign keyless OIDC signing for container images
- OpenSSF Scorecard GHA workflow
- SECURITY.md with 90-day responsible disclosure policy
- SUPPORT.md with issue triage SLAs
- CODEOWNERS covering all critical paths
- Dependabot weekly dependency updates
- Trivy/Grype container vulnerability scanning gate
- SLO documentation (p50/p95/p99 targets + error budget)
- Threat model (STRIDE format)
- CITATION.cff for academic citeability

### Security
- Section 889 — no covered telecommunications equipment from Huawei, ZTE, Hytera, Hikvision, or Dahua
- No Iron Bank, FedRAMP, CMMC, or SWFT claims (capability honesty per Anthropic RSP)
- Λ = Conjecture 1 (never a theorem) — mathematical honesty enforced

### Notes
- Warhacker June 9, 2026 release

[Unreleased]: https://github.com/szl-holdings/lutar-lean/compare/lutar-v18.0.0...HEAD
[1.0.0]: https://github.com/szl-holdings/lutar-lean/blob/main/CITATION.cff
