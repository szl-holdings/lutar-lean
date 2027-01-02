/-
Copyright © 2026 Stephen P. Lutar Jr. (SZL Holdings).
Released under the Apache-2.0 License.

# Schur-concavity of the geometric mean (V16-T6)

If y majorises x, then x is the more equal vector and Λ y ≤ Λ x.
The two-axis proof uses a single equalising transfer. The general proof uses
the doubly stochastic definition of majorization and weighted AM–GM. It
includes zero entries. Equivalence with sorted partial sums is outside
the scope of this module.

## Citations

  - Schur, I. (1923). "Über eine Klasse von Mittelbildungen mit Anwendungen
    auf die Determinantentheorie." Sitzungsberichte der Berliner Mathematischen
    Gesellschaft 22:9–20.
  - Marshall, A. W., Olkin, I., Arnold, B. C. (2011). Inequalities: Theory of
    Majorization and Its Applications.  2nd ed., Springer. §3.E, §1.A.
    DOI 10.1007/978-0-387-68276-1.
  - Hardy, G. H., Littlewood, J. E., Pólya, G. (1934). Inequalities.
    Cambridge UP. Theorem 92; §2.18.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Lutar.Axioms
import Lutar.Invariant

namespace Lutar.Lambda

open NNReal Finset

-- ============================================================
-- §1  Two-axis majorization predicate
-- ============================================================

/-- **Two-axis majorization.** For vectors x, y : Fin 2 → NNReal,
    y majorises x (written y ≻₂ x) when they have equal coordinate sum
    and the maximum of y is at least the maximum of x — equivalently,
    y is "more spread out" than x.

    This is the restriction of the standard majorization partial order
    (Marshall–Olkin–Arnold §1.A) to the two-axis case, which is sufficient
    for the kernel step in the Schur-Ostrowski transposition decomposition.

    See `Majorises` below for the doubly stochastic formulation. -/
def Majorises2 (y x : Fin 2 → NNReal) : Prop :=
  y 0 + y 1 = x 0 + x 1 ∧ max (y 0) (y 1) ≥ max (x 0) (x 1)

-- ============================================================
-- §2  Robin Hood product lemma (kernel of Schur-concavity)
-- ============================================================

/-- **Two-axis Robin Hood lemma (PROVED, kernel-checked).**

    Given axis values a, b ≥ 0 and a transfer t ≥ 0 satisfying
    t ≤ a − b (NNReal truncated subtraction), the product (a−t)·(b+t)
    is at least a·b.  At fixed sum a+b, the product is maximised when
    the two values are equal.

    **Proof (lifted to ℝ):**
    (a−t)(b+t) − ab = t(a−b) − t² = t(a−b−t).
    Since t ≥ 0 (NNReal coercion) and a−b−t ≥ 0 (from t ≤ a−b over ℝ),
    we get t(a−b−t) ≥ 0, i.e., (a−t)(b+t) ≥ ab.
    The NNReal subtraction a−t is exact (= real subtraction) because
    t ≤ a−b ≤ a implies t ≤ a. -/
theorem product_weakly_increases_under_equalising_transfer
    (a b t : NNReal) (h_ab : b ≤ a) (h_t_le : t ≤ a - b) :
    a * b ≤ (a - t) * (b + t) := by
  -- Step 1: derive t ≤ a so that NNReal.coe_sub is exact
  have h_t_le_a : t ≤ a := le_trans h_t_le (tsub_le_self)
  -- Step 2: obtain the ℝ-level bound t_real ≤ a_real - b_real
  have h_t_le_real : (t : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
    have := NNReal.coe_le_coe.mpr h_t_le
    rwa [NNReal.coe_sub h_ab] at this
  -- Step 3: key arithmetic inequality in ℝ
  -- nlinarith discharges: (a-t)(b+t) - ab = t(a-b-t) ≥ 0, since t ≥ 0 and t ≤ a-b
  have key : (a : ℝ) * b ≤ ((a : ℝ) - t) * ((b : ℝ) + t) := by
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
    nlinarith [NNReal.coe_le_coe.mpr h_ab]
  -- Step 4: transfer back to NNReal via coe injectivity
  rw [← NNReal.coe_le_coe]
  rw [NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_sub h_t_le_a,
      NNReal.coe_add]
  exact key

-- ============================================================
-- §3  Two-axis Schur-concavity of Λ (proved)
-- ============================================================

/-- **Λ two-axis Schur-concavity (PROVED, kernel-checked).**

    For the geometric mean Λ on Fin 2, equalising the pair (a, b) by
    transferring t ≥ 0 from the larger to the smaller (with t ≤ a − b)
    weakly INCREASES Λ.

    **Proof:**  Λ 2 f = (f 0 · f 1) ^ (1/2) by `Λ_def` and `Fin.prod_univ_two`.
    Since the product increases under the equalising transfer
    (`product_weakly_increases_under_equalising_transfer`) and
    `NNReal.rpow_le_rpow` is monotone (exponent 1/2 > 0), the result follows. -/
theorem lambda_two_axis_schur_concave
    (a b t : NNReal) (h_ab : b ≤ a) (h_t_le : t ≤ a - b) :
    Lutar.Λ 2 ![a, b] ≤ Lutar.Λ 2 ![a - t, b + t] := by
  -- Unfold Λ using Λ_def (k = 2 > 0)
  have hk : (0 : ℕ) < 2 := by norm_num
  rw [Λ_def hk, Λ_def hk]
  -- Simplify the Finset products over Fin 2
  simp only [Fin.prod_univ_two]
  -- Evaluate the matrix notation: ![a,b] 0 = a, ![a,b] 1 = b
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  -- Apply rpow_le_rpow (monotone) using the product lemma
  apply NNReal.rpow_le_rpow _ (by norm_num)
  exact product_weakly_increases_under_equalising_transfer a b t h_ab h_t_le

-- ============================================================
-- §4  Schur-concavity in arbitrary positive dimension
-- ============================================================

/-- The more spread-out vector y majorises x if x = D y for a doubly
    stochastic matrix D. Nonnegativity is built into the entry type.
    Comparing the same subsets of x and y would force equality by the
    singleton tests and equal total mass. -/
def Majorises {k : ℕ} (y x : Axes k) : Prop :=
  ∃ D : Fin k → Fin k → NNReal,
    (∀ i, ∑ j, D i j = 1) ∧
    (∀ j, ∑ i, D i j = 1) ∧
    (∀ i, x i = ∑ j, D i j * y j)

-- All exponents are nonnegative, so this identity holds even at z = 0.
private theorem prod_weighted_powers {k : ℕ} (z : NNReal) (w : Fin k → NNReal)
    (s : Finset (Fin k)) :
    (∏ i ∈ s, z ^ (w i : ℝ)) = z ^ ((∑ i ∈ s, w i : NNReal) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, NNReal.coe_add, ih,
      NNReal.rpow_add_of_nonneg _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]

/-- Weighted AM–GM bounds each row of D y from below. In the product of
    those bounds each yⱼ has total exponent one, by the column sums. -/
theorem lambda_schur_concave_n_axis (k : ℕ) (hk : 0 < k) (x y : Axes k)
    (h_major : Majorises y x) :
    Lutar.Λ k y ≤ Lutar.Λ k x := by
  obtain ⟨D, hrow, hcol, hx⟩ := h_major
  rw [Λ_def hk, Λ_def hk]
  apply NNReal.rpow_le_rpow _ (by positivity)
  calc
    (∏ j, y j) = ∏ j, ∏ i, y j ^ (D i j : ℝ) := by
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [prod_weighted_powers (y j) (fun i => D i j), hcol j, NNReal.coe_one,
        NNReal.rpow_one]
    _ = ∏ i, ∏ j, y j ^ (D i j : ℝ) := Finset.prod_comm
    _ ≤ ∏ i, x i := by
      apply Finset.prod_le_prod
      intro i _
      rw [hx i]
      exact NNReal.geom_mean_le_arith_mean_weighted univ (D i) y (hrow i)

/-- The uniform averaging matrix sends (1, 1/2, 0) to (1/2, 1/2, 1/2).
    Their scores are respectively 0 and 1/2. This rules out the reversed
    inequality and a relation that can only hold for identical vectors. -/
theorem schur_three_axis_regression :
    Majorises ![1, 1 / 2, 0] (fun _ : Fin 3 => 1 / 2) ∧
    Lutar.Λ 3 ![1, 1 / 2, 0] < Lutar.Λ 3 (fun _ => 1 / 2) := by
  constructor
  · refine ⟨fun _ _ => 1 / 3, ?_, ?_, ?_⟩
    all_goals
      intro i
      apply NNReal.eq
      norm_num [Fin.sum_univ_three]
  · rw [a3_normalize_proof 3 (by decide), Λ_def (by decide : 0 < 3),
      Fin.prod_univ_three]
    change ((1 : NNReal) * (1 / 2) * 0) ^ ((1 : ℝ) / (3 : ℕ)) < 1 / 2
    rw [mul_zero, NNReal.zero_rpow (by norm_num)]
    norm_num

#print axioms lambda_two_axis_schur_concave
#print axioms lambda_schur_concave_n_axis
#print axioms schur_three_axis_regression

end Lutar.Lambda
