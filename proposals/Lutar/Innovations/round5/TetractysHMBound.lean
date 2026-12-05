import Mathlib.Analysis.MeanInequalities
-- Lutar/Innovations/round5/TetractysHMBound.lean
-- TETRACTYS-HM-BOUND: HM <= GM <= AM for Lambda axes
-- Source: Hardy, Littlewood, Polya, Inequalities, CUP 1934, sec 2.5
-- Doctrine: v11 LOCKED 749/14/163 | Innovations/round5/ outside locked kernel
-- Signed-off-by: Yachay <yachay@szlholdings.ai>
-- Co-Authored-By: Perplexity Computer Agent <agent@perplexity.ai>

namespace Lutar.Innovations.Round5

open Real Finset

/-- HM ≤ GM ≤ AM for positive reals (Lambda score axes).
    Source: Hardy, Littlewood, Polya, Inequalities, CUP 1934, Section 2.5. ISBN 0-521-35880-9. -/
theorem tetractys_hm_le_gm_le_am
    (n : Nat) (hn : 0 < n) (x : Fin n → Real) (hx : ∀ i, 0 < x i)
    : (n : Real) / (Finset.univ.sum (fun i => (x i)⁻¹)) ≤
      (Finset.univ.prod (fun i => x i)) ^ ((1 : Real) / n) ∧
      (Finset.univ.prod (fun i => x i)) ^ ((1 : Real) / n) ≤
      (Finset.univ.sum (fun i => x i)) / n := by
  have hn' : 0 < (n : Real) := Nat.cast_pos.2 hn
  have hsum : (Finset.univ.sum fun _ : Fin n => (1:Real)) = (n:Real) := by
    rw [Finset.sum_const, Nat.smul_one_eq_cast, Finset.card_univ, Fintype.card_fin]
  have hsumpos : 0 < Finset.univ.sum (fun _ : Fin n => (1:Real)) := by rw [hsum]; exact hn'
  have hprodpos : 0 < Finset.univ.prod (fun i => x i) := Finset.prod_pos (fun i _ => hx i)
  have ham := Real.geom_mean_le_arith_mean (Finset.univ) (fun _ : Fin n => (1:Real)) x
    (fun _ _ => zero_le_one) hsumpos (fun i _ => le_of_lt (hx i))
  simp only [hsum, Real.rpow_one, one_mul] at ham
  have hS : 0 < Finset.univ.sum (fun i => (x i)⁻¹) := by
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact Finset.sum_pos (fun i _ => inv_pos.2 (hx i)) Finset.univ_nonempty
  have hr := Real.geom_mean_le_arith_mean (Finset.univ) (fun _ : Fin n => (1:Real))
    (fun i => (x i)⁻¹) (fun _ _ => zero_le_one) hsumpos
    (fun i _ => inv_nonneg.2 (le_of_lt (hx i)))
  simp only [hsum, Real.rpow_one, one_mul] at hr
  rw [Finset.prod_inv_distrib, Real.inv_rpow (le_of_lt hprodpos)] at hr
  have hA : 0 < (Finset.univ.prod (fun i => x i)) ^ ((n:Real)⁻¹) :=
    Real.rpow_pos_of_pos hprodpos _
  have hAne : (Finset.univ.prod (fun i => x i)) ^ ((n:Real)⁻¹) ≠ 0 := ne_of_gt hA
  have h1 := (le_div_iff₀ hn').mp hr
  have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hA)
  have e : (Finset.univ.prod (fun i => x i)) ^ ((n:Real)⁻¹) *
      (((Finset.univ.prod (fun i => x i)) ^ ((n:Real)⁻¹))⁻¹ * (n:Real)) = (n:Real) := by
    rw [← mul_assoc, mul_inv_cancel₀ hAne, one_mul]
  rw [e] at h2
  constructor
  · rw [one_div, div_le_iff₀ hS]
    exact h2
  · rw [one_div]
    exact ham

end Lutar.Innovations.Round5
