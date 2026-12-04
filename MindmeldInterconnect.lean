/-
================================================================================
  MindmeldInterconnect.lean
  SZL Holdings — Lean 4 + Mathlib formalization of the `interp_v1` write rule
  of the Latent Interconnect Protocol (AI Mindmeld absorption, OUROBOROS lap).

  Doctrine posture: EXPERIMENTAL / additive. This file is NOT folded into the
  locked Doctrine-v11 baseline (749/14/163) and does NOT touch the
  locked-proven set {F1,F4,F7,F11,F12,F18,F19,F22}. It lives OUTSIDE `Lutar/`
  so it is not counted by `.github/scripts/lean_numbers.py` (house precedent:
  `LedgerIdentities.lean`, `DiscoveryWitness.lean`).

  Source (observed, cited): PolymathicAI/AI-Mindmeld — paper arXiv 2610.30215
  Eq. (1) and `src/latent_interconnect/writes/rule.py` (WRITE_RULE =
  "interp_v1"), upstream commit 9af4696c730a3600ee16181c71089ede8865954b.
  NOT affiliated with, endorsed by, or verified by Polymathic AI.

  Scope (derived): the UNCLAMPED real-valued semantics of the rule. Upstream
  computes with EPS = 1e-6 norm clamps in floating point; the clamped variant
  and its degenerate corners (α = 1 with δ = 0 collapsing to 0, and exact
  cancellation m = 0) are deliberately NOT formalized here. They are asserted
  to their disclosed behavior by the SZL reference fixtures
  (fixtures_interp_v1.json, szl.lip.fixtures/v1) instead.

  Formalized consequences, all sorry-free and Mathlib-backed:
    * `norm_mix`  : m ≠ 0 → ‖mix h δ α‖ = ‖h‖   (norm preservation)
    * `mix_zero_alpha` : α = 0 is the identity (h ≠ 0)
    * `mix_zero_h`     : h = 0 gives 0
    * `mix_zero_delta` : δ = 0 with α < 1 gives h (h ≠ 0)
  The α = 1 direction theorem is deferred to a follow-up PR by design.
================================================================================
-/
import Mathlib.Tactic

open scoped Classical

namespace SZL.Mindmeld.Interconnect

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Inverse-norm scaling -/

/-- Inverse-norm scaling: the zero vector maps to `0`, any nonzero vector `x`
to its unit direction `‖x‖⁻¹ • x`. (Observed upstream: `u = h / |h|` computed
with an EPS clamp; the clamped variant is out of scope for this module.) -/
noncomputable def unitVec (x : V) : V :=
  if x = 0 then 0 else (‖x‖⁻¹ : ℝ) • x

theorem unitVec_zero : unitVec (0 : V) = 0 := by
  simp [unitVec]

theorem unitVec_eq {x : V} (hx : x ≠ 0) : unitVec x = (‖x‖⁻¹ : ℝ) • x := by
  simp [unitVec, hx]

theorem norm_ne_zero_of_ne {x : V} (hx : x ≠ 0) : ‖x‖ ≠ 0 := by
  intro c
  exact hx (norm_eq_zero.mp c)

theorem norm_unitVec {x : V} (hx : x ≠ 0) : ‖unitVec x‖ = 1 := by
  have hnh : ‖x‖ ≠ 0 := norm_ne_zero_of_ne hx
  rw [unitVec_eq hx, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x))]
  field_simp

theorem smul_inv_smul_cancel {x : V} {r : ℝ} (hr : r ≠ 0) :
    r • (r⁻¹ • x) = x := by
  rw [smul_smul, mul_inv_cancel₀ hr, one_smul]

/-! ### The `interp_v1` mix -/

/-- The `interp_v1` mix (observed: paper Eq. (1), upstream `rule.py`):
interpolate the slot's unit direction toward the write vector's unit
direction, then rescale to the incoming norm. -/
noncomputable def mix (h δ : V) (α : ℝ) : V :=
  (‖h‖ / ‖(1 - α) • unitVec h + α • unitVec δ‖) •
    ((1 - α) • unitVec h + α • unitVec δ)

/-- Norm preservation, the load-bearing invariant of `interp_v1`: whenever the
interpolated direction `m` is nonzero, the written state keeps the incoming
norm. The reference implementation's EPS clamps additionally collapse the
two degenerate corners (exact `m = 0` cancellation, and `α = 1` with `δ = 0`)
to zero; both are excluded by this hypothesis. -/
theorem norm_mix (h δ : V) (α : ℝ)
    (hm : ‖(1 - α) • unitVec h + α • unitVec δ‖ ≠ 0) :
    ‖mix h δ α‖ = ‖h‖ := by
  simp only [mix, norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonneg (div_nonneg (norm_nonneg h) (norm_nonneg _))]
  field_simp

/-- Documented consequence (observed): `α = 0` leaves the incoming state
unchanged, for nonzero `h`. -/
theorem mix_zero_alpha {h δ : V} (hh : h ≠ 0) : mix h δ 0 = h := by
  have hnh : ‖h‖ ≠ 0 := norm_ne_zero_of_ne hh
  simp only [mix, sub_zero, one_smul, zero_smul, add_zero]
  rw [norm_unitVec hh, div_one, unitVec_eq hh]
  exact smul_inv_smul_cancel hnh

/-- Documented consequence (observed): `h = 0` gives `0`. -/
theorem mix_zero_h (δ : V) (α : ℝ) : mix (0 : V) δ α = 0 := by
  simp only [mix, unitVec_zero, smul_zero, zero_add, norm_zero, zero_div,
    zero_smul]

/-- Documented consequence (observed): `δ = 0` with `α < 1` gives `h`, for
nonzero `h`. -/
theorem mix_zero_delta {h : V} {α : ℝ} (hh : h ≠ 0) (hα : α < 1) :
    mix h (0 : V) α = h := by
  have hnh : ‖h‖ ≠ 0 := norm_ne_zero_of_ne hh
  have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm (ne_of_lt hα))
  have h1ann : 0 ≤ 1 - α := by linarith
  simp only [mix, unitVec_zero, smul_zero, add_zero]
  rw [norm_smul, norm_unitVec hh, Real.norm_eq_abs, abs_of_nonneg h1ann,
    mul_one, unitVec_eq hh, smul_smul, div_mul_cancel₀ _ h1a]
  exact smul_inv_smul_cancel hnh

end SZL.Mindmeld.Interconnect
