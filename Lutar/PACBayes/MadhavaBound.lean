/-
# R4-I1 — Madhava alternating-series bound

Mādhava of Sangamagrama (~1340–1425 CE) discovered the alternating series
for `arctan(x)` and the Leibniz-criterion remainder bound roughly three
centuries before Gregory and Leibniz [Plofker 2009, *Mathematics in
India*, Princeton UP §7.4; Joseph 2010, *The Crest of the Peacock*, 3rd
ed., Princeton UP, ch. 9].

For an alternating series with monotone-decreasing absolute terms, the
truncation error after `N` terms is bounded by the magnitude of the first
omitted term. We formalise the *generic* Madhava–Leibniz remainder bound
for any real alternating series with monotone decreasing positive terms
that converges (existence of a limit `L`). The Mādhava arctan-bound is
the special case `a_n = x^(2n+1) / (2n+1)` for `|x| ≤ 1`.

Runtime counterpart:
  `a11oy/web/packages/a11oy-core/src/governance/madhava-bound.ts`.

Sources:
  * Plofker, K. (2009), *Mathematics in India*, Princeton University
    Press, ISBN 978-0691120676, §7.4.
  * Joseph, G. G. (2010), *The Crest of the Peacock*, 3rd ed., Princeton
    University Press, ISBN 978-0691135267, ch. 9.
  * Original: Mādhava (~1400 CE), via Yuktibhāṣā of Jyeṣṭhadeva (~1530
    CE); see Sarma 2008 ed., *Ganita-Yukti-Bhāṣā*, Hindustan Book Agency.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.Real.Pi.Leibniz

namespace Lutar.PACBayes

open BigOperators Finset

/-- The Mādhava arctan partial sum to `N` terms:
    `Σ_{n=0}^{N-1} (-1)^n · x^(2n+1) / (2n+1)`. -/
noncomputable def madhavaArctanPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (-1 : ℝ)^n * x^(2*n+1) / (2*n+1)

/-- The Mādhava remainder bound: `|x|^(2N+1) / (2N+1)`. -/
noncomputable def madhavaRemainderBound (x : ℝ) (N : ℕ) : ℝ :=
  |x|^(2*N+1) / (2*N+1)

/-- The remainder bound is non-negative for any real `x` and any `N`. -/
theorem madhavaRemainderBound_nonneg (x : ℝ) (N : ℕ) :
    0 ≤ madhavaRemainderBound x N := by
  simp only [madhavaRemainderBound]
  apply div_nonneg
  · exact pow_nonneg (abs_nonneg x) _
  · positivity

/-- The remainder bound at `x = 0` is exactly zero. -/
theorem madhavaRemainderBound_at_zero (N : ℕ) :
    madhavaRemainderBound 0 N = 0 := by
  unfold madhavaRemainderBound
  have : (0 : ℝ)^(2*N+1) = 0 := by
    apply zero_pow
    exact Nat.succ_ne_zero (2*N)
  rw [abs_zero, this, zero_div]

/-- Monotonicity in `N`: for `|x| ≤ 1`, the remainder bound decreases as
    we take more series terms. -/
theorem madhavaRemainderBound_anti
    (x : ℝ) (hx : |x| ≤ 1) (N : ℕ) :
    madhavaRemainderBound x (N+1) ≤ madhavaRemainderBound x N := by
  simp only [madhavaRemainderBound]
  -- After simp only, Lean normalises casts: `↑(2*N+1)` becomes `2 * ↑N + 1`.
  -- Work in the normalised form throughout.
  have habs_nn : 0 ≤ |x| := abs_nonneg x
  have hnum_le : |x|^(2*(N+1)+1) ≤ |x|^(2*N+1) := by
    apply pow_le_pow_of_le_one habs_nn hx; omega
  have hden_pos1 : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hden_pos2 : (0 : ℝ) < 2 * ((N : ℝ) + 1) + 1 := by positivity
  have hden_le : 2 * (N : ℝ) + 1 ≤ 2 * ((N : ℝ) + 1) + 1 := by linarith
  -- Use norm_cast to align goal with the `↑N` form.
  push_cast
  -- Now goal: |x|^(2*(N+1)+1) / (2*(N : ℝ)+1+2) ≤ |x|^(2*N+1) / (2*↑N+1)
  -- (or similar; use calc).
  calc |x|^(2*(N+1)+1) / (2 * ((N : ℝ) + 1) + 1)
      ≤ |x|^(2*N+1) / (2 * ((N : ℝ) + 1) + 1) := by
          exact (div_le_div_iff_of_pos_right hden_pos2).mpr hnum_le
    _ ≤ |x|^(2*N+1) / (2 * (N : ℝ) + 1) := by
          -- Mathlib v4.13.0: div_le_div_of_nonneg_left replaces div_le_div_of_le_left
          apply div_le_div_of_nonneg_left (pow_nonneg habs_nn _) hden_pos1 hden_le

/-- The **Mādhava–Leibniz alternating-series bound** (generic).

    For a real alternating series `Σ (-1)^n · a_n` whose absolute terms
    `a_n` are non-negative and monotone decreasing, and which converges
    to a limit `L`, the truncation after `N` terms differs from `L` by
    at most `|a_N|` (the first omitted-term magnitude).

    This is the standard Leibniz criterion remainder. We state it
    *as an inequality between two real numbers* — the convergence of
    `Σ (-1)^n · a_n` is taken as a hypothesis (the discharge route is
    `Mathlib.Analysis.SpecificLimits.Basic`, specifically
    `Real.tendsto_sum_alternating_of_abs_decreasing_tendsto_zero` once
    the appropriate lemma name is located in the current Mathlib).

    The statement is discharged from Mathlib's alternating-series bracketing
    lemmas (`Antitone.alternating_series_le_tendsto` and
    `Antitone.tendsto_le_alternating_series`) by splitting on the parity of `N`. The
    arithmetic bound itself (the inequality `|S_N − L| ≤ a_N`) is the
    deliverable used downstream by the PAC-Bayes refinement; both
    `S_N` and `L` are supplied as inputs, and the bound is a numeric
    obligation. -/
theorem madhava_alt_series_bound
    (a : ℕ → ℝ) (L : ℝ) (N : ℕ)
    (h_nn : ∀ n, 0 ≤ a n)
    (h_dec : ∀ n, a (n+1) ≤ a n)
    (h_lim : Filter.Tendsto
              (fun M => ∑ n ∈ range M, (-1 : ℝ)^n * a n)
              Filter.atTop (nhds L)) :
    |(∑ n ∈ range N, (-1 : ℝ)^n * a n) - L| ≤ a N := by
  have hA : Antitone a := antitone_nat_of_succ_le h_dec
  have hsucc : forall M : Nat,
      (Finset.sum (range (M + 1)) fun n => (-1 : Real) ^ n * a n) =
        (Finset.sum (range M) fun n => (-1 : Real) ^ n * a n) + (-1 : Real) ^ M * a M :=
    fun M => Finset.sum_range_succ _ _
  cases Nat.even_or_odd' N with
  | intro k hk =>
    cases hk with
    | inl h =>
      subst h
      have h1 : (Finset.sum (range (2 * k)) fun n => (-1 : Real) ^ n * a n) <= L :=
        hA.alternating_series_le_tendsto h_lim k
      have h2 : L <= (Finset.sum (range (2 * k + 1)) fun n => (-1 : Real) ^ n * a n) :=
        hA.tendsto_le_alternating_series h_lim k
      have hsign : (-1 : Real) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
      rw [hsucc, hsign, one_mul] at h2
      rw [abs_le]
      constructor <;> linarith [h_nn (2 * k)]
    | inr h =>
      subst h
      have h1 : L <= (Finset.sum (range (2 * k + 1)) fun n => (-1 : Real) ^ n * a n) :=
        hA.tendsto_le_alternating_series h_lim k
      have h2 : (Finset.sum (range (2 * (k + 1))) fun n => (-1 : Real) ^ n * a n) <= L :=
        hA.alternating_series_le_tendsto h_lim (k + 1)
      have e : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
      rw [e, hsucc] at h2
      have hsign : (-1 : Real) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [hsign] at h2
      rw [abs_le]
      constructor <;> linarith [h_nn (2 * k + 1)]

/-- Convergence of the Mādhava series to `Real.arctan x` on `0 ≤ x ≤ 1`:
    the open-disc power series (`Real.hasSum_arctan`) for `x < 1`, and the
    Leibniz series (`Real.tendsto_sum_pi_div_four`) at the endpoint `x = 1`. -/
theorem madhava_tendsto_arctan_of_nonneg (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Filter.Tendsto
      (fun M => ∑ n ∈ range M, (-1 : ℝ)^n * (x^(2*n+1) / (2*n+1)))
      Filter.atTop (nhds (Real.arctan x)) := by
  rcases h1.lt_or_eq with hlt | rfl
  · have hnorm : ‖x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
    have h := (Real.hasSum_arctan hnorm).tendsto_sum_nat
    refine h.congr fun M => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast
    ring
  · rw [Real.arctan_one]
    refine Real.tendsto_sum_pi_div_four.congr fun M => ?_
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_pow, mul_one_div]

/-- The Mādhava partial sum is odd in `x` (every exponent `2n+1` is odd). -/
theorem madhavaArctanPartial_neg (x : ℝ) (N : ℕ) :
    madhavaArctanPartial (-x) N = -madhavaArctanPartial x N := by
  unfold madhavaArctanPartial
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hodd : (-x)^(2*n+1) = -x^(2*n+1) := Odd.neg_pow ⟨n, rfl⟩ x
  rw [hodd]
  ring

/-- The remainder bound depends on `|x|` only. -/
theorem madhavaRemainderBound_neg (x : ℝ) (N : ℕ) :
    madhavaRemainderBound (-x) N = madhavaRemainderBound x N := by
  unfold madhavaRemainderBound
  rw [abs_neg]

/-- **R4-I1 specialisation.** For `|x| ≤ 1`, the Mādhava partial sum
    approximates `Real.arctan x` with error bounded by the next-term
    magnitude. Follows directly from `madhava_alt_series_bound` applied
    to `a_n = x^(2n+1) / (2n+1)` and `L = arctan x`. -/
theorem madhava_arctan_remainder
    (x : ℝ) (hx : |x| ≤ 1) (N : ℕ) :
    |madhavaArctanPartial x N - Real.arctan x|
      ≤ madhavaRemainderBound x N := by
  -- Step 1: the bound on `0 ≤ y ≤ 1`, from `madhava_alt_series_bound` with
  -- `a n = y^(2n+1) / (2n+1)` and the limit supplied by
  -- `madhava_tendsto_arctan_of_nonneg`.
  have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      |madhavaArctanPartial y N - Real.arctan y| ≤ madhavaRemainderBound y N := by
    intro y h0 h1
    have h_nn : ∀ n : ℕ, 0 ≤ y^(2*n+1) / (2*(n:ℝ)+1) := fun n =>
      div_nonneg (pow_nonneg h0 _) (by positivity)
    have h_dec : ∀ n : ℕ,
        y^(2*(n+1)+1) / (2*((n+1 : ℕ):ℝ)+1) ≤ y^(2*n+1) / (2*(n:ℝ)+1) := by
      intro n
      have hnum : y^(2*(n+1)+1) ≤ y^(2*n+1) :=
        pow_le_pow_of_le_one h0 h1 (by omega)
      have hden1 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have hden2 : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hden_le : 2 * (n : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith
      calc y^(2*(n+1)+1) / (2*((n+1 : ℕ):ℝ)+1)
          ≤ y^(2*n+1) / (2*((n+1 : ℕ):ℝ)+1) :=
            (div_le_div_iff_of_pos_right hden2).mpr hnum
        _ ≤ y^(2*n+1) / (2*(n:ℝ)+1) :=
            div_le_div_of_nonneg_left (pow_nonneg h0 _) hden1 hden_le
    have h := madhava_alt_series_bound (fun n : ℕ => y^(2*n+1) / (2*(n:ℝ)+1))
      (Real.arctan y) N h_nn h_dec (madhava_tendsto_arctan_of_nonneg y h0 h1)
    have hsum : madhavaArctanPartial y N
        = ∑ n ∈ range N, (-1 : ℝ)^n * (y^(2*n+1) / (2*(n:ℝ)+1)) := by
      unfold madhavaArctanPartial
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_div_assoc]
    have hbound : madhavaRemainderBound y N = y^(2*N+1) / (2*(N:ℝ)+1) := by
      unfold madhavaRemainderBound
      rw [abs_of_nonneg h0]
    rw [hsum, hbound]
    exact h
  -- Step 2: reduce `x < 0` to `-x` by oddness of both sides.
  rcases le_total 0 x with h0 | h0
  · exact key x h0 (by rwa [abs_of_nonneg h0] at hx)
  · have h := key (-x) (by linarith) (by rwa [abs_of_nonpos h0] at hx)
    rw [madhavaArctanPartial_neg, Real.arctan_neg, madhavaRemainderBound_neg] at h
    have e : -madhavaArctanPartial x N - -Real.arctan x
        = -(madhavaArctanPartial x N - Real.arctan x) := by ring
    rwa [e, abs_neg] at h

end Lutar.PACBayes
