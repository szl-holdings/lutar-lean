# STATUS.md — lutar-lean (Lean 4 Proof Kernel)

**Historical snapshot:** 2026-06-12; locked Doctrine v11 at `c7c0ba17`.
**Historical locked counts:** 749 declarations / 14 unique axioms / 163 tracked sorries.

## How to read the counts

| Record | What it measures |
|---|---|
| 163 on 12 June 2026 | Historical Doctrine v11 snapshot above. |
| [Sorry gate](.github/workflows/sorry-gate.yml) | `SORRY_BASELINE` is the maximum allowed by CI. The [scoreboard](SORRIES.md) records **48** on 28 December 2026 and separately reports three excluded proposal tokens. The old baseline of 67 is historical. |
| [Lexical inventory](.github/data/lean_numbers.json) | The snapshot for `1463d3c3` on 28 December 2026 recorded 1,533 declarations, 24 unique declared axiom names and 249 occurrences in the `sorries_noncomment` field. |

The [gate scanner](count_sorries.py) strips block and line comments before
counting tokens and excludes the top-level `proposals/` mirror. It walks
source files independently of the Lean import graph. The
[inventory script](.github/scripts/lean_numbers.py) uses a different set of paths and a
line-based comment filter. Neither metric is a count of proved theorems.
For the current CI limit, read the workflow pin.

### Hoeffding tail bound

[`hoeffding_mgf_tail_bound`](Lutar/PACBayes.lean#L393-L423) gives a
one-sided bound conditional on the declared
[`MomentSubGaussian` axiom](Lutar/PACBayes.lean#L233).
A proof without `sorry` can still use this assumption. The Python helper
`hoeffding_tail` computes a capped two-sided expression, which requires a
separate correspondence argument.

---

## What's Live

- **Lean 4 proof kernel** — formal proofs of the Λ aggregator
- **Historical locked-v11 numbers only** — 749 declarations / 14 unique axioms (15 raw, 1 duplicate) / 163 tracked sorries (112 baseline + 51 Putnam); see the scope table above for later measurements.
- **Replay hash** — c7c0ba17
- **`lean_numbers.py`** — CI script regenerates canonical numbers on every push
- **CITATION.cff** — citable, ORCID 0009-0001-0110-4173
- **Ouroboros thesis concept DOI** — [10.5281/zenodo.19944926](https://doi.org/10.5281/zenodo.19944926)

## What's Experimental

- **Putnam sorry reduction** — 51 Putnam sorries are open; reduction in progress
- **Mathlib alignment** — periodic Mathlib upgrades may require proof adjustments
- **Theorem U (`Lutar/Uniqueness/`)** — a CONDITIONAL Λ-uniqueness reframing, additive and
  EXPERIMENTAL (NOT folded into the locked 749/14/163 @ c7c0ba17 baseline; locked-proven stays
  EXACTLY 8 {F1,F4,F7,F11,F12,F18,F19,F22} @ kernel c7c0ba17). Introduces the audit-invariant equivalence `≈Λ` (`LambdaEquiv`:
  a genuine `Equivalence` + `Decidable` + the `lambdaEquiv_nondegenerate` anti-vacuity guard — the
  proven A1–A5 counterexample `maxAgg` is `≉Λ` to `Λ 2`, so "uniqueness modulo `≈Λ`" is non-trivial),
  the `IdentifiabilityAssumptions` (IA) bundle with `FactorAssumptions`/`SeparableAssumptions`
  bridges, and **Theorem U** (`TheoremU_LambdaUnique`) proving any two IA-solutions are `≈Λ`
  (indeed `=`) **BY REDUCTION** to the already-proven `Round13.lambda_unique_of_separable` /
  `lambda_unique_of_factors` — NO new `axiom` token, no proof placeholder. The unconditional
  statement `Conjecture1_LambdaUnique` ships **statement-only**: Λ stays **Conjecture 1**
  (machine-checked false as stated). A dedicated axiom-hygiene CI gate in `lake-build.yml` enforces
  the no-axiom / no-placeholder invariant; see `DEPENDENCY_MAP.md`.
- **Machine-checked experimental backbones (NOT locked-8)** — recently merged, `lake`-verified Lean modules that are PROPOSED engineering backbones, deliberately **outside** the locked set (the locked-proven formula count stays EXACTLY 8 {F1,F4,F7,F11,F12,F18,F19,F22}; Λ-uniqueness stays **Conjecture 1** — OPEN, machine-checked FALSE as stated) and **not** injected into the auto-generated `VERIFIED_THEOREMS.md`: `Lutar/Allodial.lean` ([#229](https://github.com/szl-holdings/lutar-lean/pull/229), `783a38d0`), `Lutar/Entanglement.lean` ([#230](https://github.com/szl-holdings/lutar-lean/pull/230), `7b344e11`), `Lutar/Neuroplasticity.lean` ([#231](https://github.com/szl-holdings/lutar-lean/pull/231), `9a0dcc77`) — each sorry-free, Mathlib/core-axiom-only. Honest index: [`szl-papers/thesis/EXPERIMENTAL_LEAN_THEOREMS.md`](https://github.com/szl-holdings/szl-papers/blob/main/thesis/EXPERIMENTAL_LEAN_THEOREMS.md).

## Uniqueness tracking (Doctrine v11 citation rule)

Any Λ-uniqueness claim cites **Theorem U** / **U₁** / **U₂** — uniqueness modulo the
audit-invariant equivalence `≈Λ` under the Identifiability Assumptions (IA); strict `=`
only under the `Anchored`/`Normalized` predicate. Source: [`Lutar/Uniqueness/TheoremU.lean`](./Lutar/Uniqueness/TheoremU.lean),
ledger [`DEPENDENCY_MAP.md`](./DEPENDENCY_MAP.md). The [overclaim guard](./.github/workflows/overclaim-guard.yml)
fails CI on any unqualified Λ-uniqueness or Conjecture-1 overclaim.

| Result | Status |
|---|---|
| **Theorem U** (`TheoremU_LambdaUnique`) — uniqueness modulo `≈Λ` under IA | **REAL · CONDITIONAL** (axiom-free, no `sorry`) |
| **Corollary U₁** (`CorollaryU1_LambdaUnique_Separable`) | **REAL · CONDITIONAL** |
| **Corollary U₂** (`CorollaryU2_LambdaUnique_Factors`) | **REAL · CONDITIONAL** |
| strict `=` under `Anchored`/`Normalized` (`TheoremU_LambdaUnique_eq`) | **REAL · CONDITIONAL** |
| **Conjecture 1** (`Conjecture1_LambdaUnique`) — unconditional uniqueness | **OPEN / DEMO** — statement-only, machine-checked FALSE as stated; bounty `lambda-bounty` |

## What's Deprecated

Nothing deprecated in this repo.

---

*Co-Authored-By: Perplexity Computer Agent*
*Doctrine v11 — 749/14/163 — c7c0ba17*
