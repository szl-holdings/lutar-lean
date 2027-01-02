# Sorry Scoreboard

_Updated 2026-12-28 UTC_

- Open `sorry` in the gate scan (comment-stripped): **48**
- Pinned baseline: **48** (no-increase gate)
- Target: **0** (sorry-free)
- Excluded `proposals/` scratch mirror (UNVERIFIED, not in `lake build`): **3** — disclosed, not gated (see proposals/INDEX.md)

CI (`sorry-gate`) rejects any change that increases the gate count above the pinned baseline. The `proposals/` mirror holds LLM candidate proofs staged for PhD review; its sorries are reported here but excluded from the gate because they duplicate corpus originals already inside the baseline.

## Baseline change log

- **51 → 48** (2026-12-28, kernel-rejection repair, branch under review): the scan
  found 50 on `main` at `096d2bf`, one below the pin. Two obligations close here:
  - `Lutar/PACBayes/MadhavaBound.lean`: the arctangent series remainder
    (`madhava_arctan_remainder`) is PROVED, zero new axioms.
  - `Lutar/Innovations/round10/PhysicsGaugeSymmetry.lean`: `A5_not_forced_by_A1_A4`
    is RESTATED, then proved. It was stated over `LutarAxioms`, which has contained
    A5 since 2026-06-02, so the old statement had become false. The new one is over
    A1-A4 alone, with an explicit witness (`skewMean`).

  Thirteen other `sorry` were already inside this count but in files the kernel
  rejected, so no axiom census could see them. Those files compile again. The
  census sees thirteen more holes; the corpus has none it did not have before.

- **52 → 51** (2026-12-04, [#410](https://github.com/szl-holdings/lutar-lean/pull/410) update, branch under review):
  `Lutar/Knot/Bracket.lean` (FRONTIER SCAFFOLD - NOT imported by `Lutar.lean`,
  NOT in `lake build`, so no compiled-corpus behavior change) retires its
  LAST tracked sorry: `sorry_bracket_addCircle` is DELETED, not kept, and
  replaced by `bracket_addCircle_eval`, PROVED in evaluation form:
  for a diagram whose smoothings all have at least one loop,
  `evalSLP (bracket (addCircle D)) a ainv
  = evalSLP delta a ainv * evalSLP (bracket D) a ainv`
  under the honest side condition `a * ainv = 1`. The LAP 61 raw
  monomial-bag statement was NOT honest (polynomial multiplication
  permutes the bag), so it is replaced rather than proved; the side
  condition is honest too: without it `A^e * A^(-e)` can evaluate away
  from 1 and the interchange argument is false. The proof builds the
  multiplicative half of the state-sum interchange machinery:
  `evalMono_mul` (monomial multiplication is evaluation-multiplicative,
  four exponent sign cases, with the Nat bridges out of `Int`
  constructor equations made by a defeq coercion restatement +
  `Int.negSucc_eq` + `omega`, since `omega` treats raw `Int.ofNat` /
  `Int.negSucc` atoms as opaque), `pmul_eval`, `shift_eval`,
  `evalSLP_bracket_sum`, and `term_addCircle_eval`; only core Int ring
  lemmas (`Int.mul_assoc`, `Int.mul_comm`, `Int.mul_left_comm`,
  `Int.add_mul`, `Int.negSucc_eq`), no Mathlib. The module is now
  SORRY-FREE. Machine-checked standalone with Lean 4.34.1 (device
  harness receipt: exit 0, ZERO sorry warnings, `#print axioms` shows
  propext/Quot.sound only, no sorryAx anywhere in the module). Zero
  edits to files outside `Lutar/Knot/Bracket.lean`; the `lake build`
  target set is unchanged.

- **55 → 52** (2026-12-04, [#410](https://github.com/szl-holdings/lutar-lean/pull/410) update, branch under review):
  `Lutar/Knot/Bracket.lean` (FRONTIER SCAFFOLD - NOT imported by `Lutar.lean`,
  NOT in `lake build`, so no compiled-corpus behavior change) retires three of
  its four tracked sorries. `sorry_bracket_canonicalize` and
  `sorry_bracket_canonicalize_sound` are now PROVED: the canonical form of the
  monomial-bag Laurent representation (strictly ascending exponents, like
  exponents collected, zero coefficients dropped) via a sorted-insert `cinsert`
  fold, with evaluation soundness `evalSLP (canonicalize p) = evalSLP p` built
  from `evalSLP_padd` (evaluation is additive over the bag append) and
  `cinsert_sound` (one sorted insert preserves evaluation).
  `sorry_bracket_kink_R1` is retired by an HONEST RESTATEMENT over the
  canonical form: `canonicalize (bracket kinkedKnot) = mono 3 (-1)` (the raw
  bag [(3,-1), (-1,-1), (-1,1)] canonicalizes by cancelling the two A^(-1)
  monomials), PROVED by pure kernel computation. Supporting proved lemmas:
  `evalMono_zero`, `evalMono_combine`, `evalSLP_padd`, `cinsert_sound`, using
  only core Int ring lemmas (`Int.add_assoc`, `Int.add_left_comm`,
  `Int.add_mul`, `Int.zero_add`; the zero-coefficient monomial evaluation is
  closed by `omega`); no Mathlib. `bracket_addCircle` remains the single
  tracked sorry in the module (LAP 63 target: the multiplicative half of the
  state-sum interchange). Machine-checked standalone with Lean 4.34.1 (device
  harness receipt: exit 0, exactly one `sorry` warning, `#print axioms` sorryAx
  exactly on the retained declaration). Zero edits to files outside
  `Lutar/Knot/Bracket.lean`; the `lake build` target set is unchanged.

- **51 → 55** (2026-12-04, knot-bracket scaffold wave):
  `Lutar/Knot/Bracket.lean` (FRONTIER SCAFFOLD - NOT imported by `Lutar.lean`,
  NOT in `lake build`, so no compiled-corpus behavior change) adds four tracked
  sorries: `sorry_bracket_canonicalize` (collect like exponents, drop zero
  coefficients in the monomial-bag Laurent representation),
  `sorry_bracket_canonicalize_sound` (evaluation soundness of that
  canonicalization), `sorry_bracket_kink_R1` (positive-kink relation
  bracket(kinked unknot) = -A^3, blocked on canonicalize), and
  `sorry_bracket_addCircle` (disjoint-circle rule, blocked on the
  sum/multiplication interchange). The module is the absorption of
  Prathamesh, *Formalising Knot Theory in Isabelle/HOL* (ITP 2015,
  DOI 10.1007/978-3-319-22102-1_29) into Lean 4: the Kauffman bracket
  state-sum definitions and the base witnesses (bracket of the unknot = 1,
  n+1 split circles = delta^n, degenerate zero-loop convention) are PROVED
  and machine-checked standalone with Lean 4.34.1 (device harness receipt:
  `#print axioms` shows propext-only / no axioms for the proved results,
  sorryAx exactly on the four tracked declarations). Zero new axioms;
  zero edits to existing files; the `lake build` target set is unchanged.

- **52 → 51** (2026-11-20, [#390](https://github.com/szl-holdings/lutar-lean/pull/390), branch under review):
  `Lutar/Putnam/P_B4.lean` replaced the tracked `entry_bound` sorry with a strong-induction predecessor proof. The targeted GitHub Actions Lean 4.35.0/Mathlib 4.35.0 step compiled the exact file and checked `#print axioms entry_bound` for `sorryAx`. This ratchet counts one fewer source placeholder; the PR still requires complete green CI and independent human review, and is not a main-branch/production promotion. `putnam_B4_correct` and `n2_base_case` remain open.


- **53 → 52** (2026-11-19, [#384](https://github.com/szl-holdings/lutar-lean/pull/384)):
  `Lutar/Putnam/P_A5.lean` retired the `f_n2_up` tracked sub-sorry
  (`sorry_p_A5_n2_up`): the n=2 alternating count is closed by a Unique-card argument.
  The sign condition at position 0 (alt_seq_up 2 is all +1 on Fin 1) forces
  σ applied to position 1 to exceed σ applied to position 0;
  with both Fin 2 values in {0, 1}, omega pins them to 1 and 0, Equiv ext
  forces the permutation to be the identity, so the counted subtype is a
  singleton and `Fintype.card_unique` returns exactly 1.
  `putnam_A5_correct` and `non_alt_strictly_smaller` keep their open placeholders.
- **54 → 53** (2026-11-19, [#378](https://github.com/szl-holdings/lutar-lean/pull/378)):
  `Lutar/Putnam/P_A4.lean` retired the `k_eq_one_impossible` tracked sub-sorry
  (`sorry_p_A4_k1_impossible`): after `rw [h02] at hiff`, the pair (0, 2)
  commutes by the file's own 1x1 `all_commute` lemma, `hiff.mp` turns that
  into (2 : N) in {0, 1, 2024}, and `hmem` (`norm_num` on set membership)
  finishes the contradiction. The dead `simp at hiff` rewrite is removed.
  `putnam_A4_correct` keeps its two genuinely open construction placeholders.
  Zero new axioms; Putnam/ is outside the locked-8.
- **55 → 54** (2026-11-19, [#377](https://github.com/szl-holdings/lutar-lean/pull/377)):
  `Lutar/Innovations/round5/TetractysHMBottleneck.lean` retired its single tracked
  ‘HM bottleneck’ placeholder by DELEGATION: each rpow (-1) summand is bridged to a
  clean inverse (`Real.rpow_neg_one`), then the pure order/field core is delegated
  to the placeholder-free, kernel-checked `Lutar.Wave13.Sweep.hm_bottleneck_clean`
  (Hardy–Littlewood–Pólya 1934 sec 2.5, landed in Wave13 as the clean-statement
  companion). Like #373/#374 the module was previously never compiled (nothing
  imported it) — it is now wired into `Lutar.lean` so the CI lake build
  machine-checks the whole delegation. Zero new axioms; Innovations/round5 is
  outside the locked-8.
- **56 → 55** (2026-11-19, [#376](https://github.com/szl-holdings/lutar-lean/pull/376)):
  `Lutar/Putnam/P_B5.lean` retired one of its three tracked sub-sorries: the
  `inv_neg_one` helper's placeholder (“needs ZMod arithmetic”) is now the explicit
  three-step computation — `Nat.cast_sub` (`1 ≤ p` derived from the standing
  `hp3 : 3 < p`), `ZMod.natCast_self`, `zero_sub` — after which the pre-existing
  `ZMod.inv_neg_one` invocation closes the lemma. The B5 Weil-bound core
  (`putnam_B5_correct`) and the partition lemma remain TRACKED with their sorries;
  nothing outside `Lutar/Putnam/P_B5.lean` changed. Zero new axioms; Putnam/ is
  outside the locked-8.
- **57 → 56** (2026-11-17, [374](https://github.com/szl-holdings/lutar-lean/pull/374)):
  `Lutar/Innovations/round5/CodonK4Compress.lean` retired its single tracked
  `sorry` (`canonicalCodon`, the K4-orbit lex-min) by computing it as an
  explicit 4-way minimum over the diagonal Klein-four orbit (Jose & Zamudio
  2017 codon symmetry; constructor order C < A < U < G). Like its sibling
  (#373) the file was previously never compiled (ASCII `x` def bug, no
  importer) — now fixed and wired into the lake build. Zero new axioms;
  Innovations/round5 is outside the locked-8.
- **60 → 57** (2026-11-17, [#373](https://github.com/szl-holdings/lutar-lean/pull/373)):
  `Lutar/Innovations/round5/CodonRoundTrip.lean` retired its three tracked
  `sorry` obligations by filling the standard genetic-code tables verbatim
  (64 codon cases → 21 targets, Lenstra 2014 citation already on the file) and
  the canonical lex-first section (constructor order C < A < U < G); the
  round-trip theorem is proved by structural cases + definitional reduction
  (`cases aa <;> rfl`). The file — previously NEVER compiled (nothing imported
  it; its `def Codon` line used a literal ASCII `x` in place of the product
  symbol, so it could not have parsed) — is now imported from `Lutar.lean`,
  so the CI lake build machine-checks it. Zero new axioms; Innovations/round5
  is outside the locked-8.


- **61 → 60** (2026-11-17, [#370](https://github.com/szl-holdings/lutar-lean/pull/370)):
  `Lutar/Puriq/Formulas/F23_Uniqueness.lean` retired its single tracked `sorry`
  (`STEP2_MONOTONE_ADDITIVE_CONTINUOUS`) by delegating the file-local
  `monotone_additive_linear` to the sorry-free
  `Lutar.Round13.monotone_additive_linear` (rational squeeze; no continuity
  assumed; zero new axioms; same statement and signature). One compiled-corpus
  `sorry` removed; nothing else changed.
- **67 → 61** (2026-10-22, [#325](https://github.com/szl-holdings/lutar-lean/pull/325)):
  the gate was ratcheted to the measured count. `count_sorries.py` reported
  `TOTAL_SORRIES=61` outside `proposals/` at `0970b2f1` (2026-10-21), so the old
  pin of 67 would have let six new `sorry` land unnoticed. The two
  `Lutar/Materials/` ROADMAP scaffolds below still carry their tracked `sorry`
  and are inside the 61.
- **65 → 67** (Materials frontier wave): added two HONEST ROADMAP scaffolds under
  `Lutar/Materials/`, each carrying exactly one tracked `sorry`. These are
  **NOT folded into the locked-8** proven set {F1,F4,F7,F11,F12,F18,F19,F22} @
  kernel `c7c0ba17`, and are **NOT imported by `Lutar.lean`** (so they are not
  in `lake build`); they are counted by `count_sorries.py` (which walks all
  non-`proposals/` `.lean` files) and are therefore disclosed here transparently:
  - `Lutar/Materials/PDDInjective.lean` — `pdd_injective_on_isometry_classes`:
    CONJECTURE that the Pointwise-Distance-Distribution fingerprint is injective
    on isometry-classes of crystal structures. Empirically supported
    (Widdowson–Kurlin, ~660k CSD structures) and provable under genericity, but
    UNPROVEN unconditionally. Backs `/api/a11oy/v1/materials/novelty`.
  - `Lutar/Materials/PACBayesMaterials.lean` — `pac_bayes_materials_bound`:
    the scalar statement is false as written. With n = 100, δ = 1/2,
    kl = empiricalRisk = 0 and populationRisk = 1, its assumptions hold
    but the proposed upper bound is √(log(40)/200) < 1. The tracked
    obligation needs a probabilistic reformulation. The fixed-statistic
    result in `Lutar/PACBayes.lean` cannot supply it. The numerical
    expression is unchanged.
