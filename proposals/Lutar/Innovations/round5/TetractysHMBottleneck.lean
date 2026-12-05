import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

namespace Lutar.Innovations.Round5

/-- If HM < threshold but each x_i > 0, then exists i such that x_i < threshold.
    Proof: by_contra all x_i >= threshold => HM >= threshold (contradiction).
    Source: Hardy, Littlewood, Polya (1934), sec 2.5. -/
theorem tetractys_hm_bottleneck
    (n : Nat) (hn : 0 < n) (x : Fin n -> Real) (hx : forall i, 0 < x i)
    (threshold : Real) (ht : 0 < threshold)
    (hHM_low : (n : Real) / (Finset.univ.sum (fun i => (x i)^(-(1:Real)))) < threshold)
    : exists i : Fin n, x i < threshold := by
  by_contra h
  push_neg at h
  have hconv : ∀ i, (x i)^(-(1:Real)) = (x i)⁻¹ := fun i => Real.rpow_neg_one (x i)
  have hsum' : Finset.univ.sum (fun i => (x i)^(-(1:Real))) = Finset.univ.sum (fun i => (x i)⁻¹) :=
    Finset.sum_congr rfl (fun i _ => hconv i)
  rw [hsum'] at hHM_low
  have hinv : ∀ i, (x i)⁻¹ ≤ threshold⁻¹ := fun i => (inv_le_inv₀ (hx i) ht).mpr (h i)
  have hS_le : Finset.univ.sum (fun i => (x i)⁻¹) ≤ (n:Real) * threshold⁻¹ := by
    have h1 : Finset.univ.sum (fun i => (x i)⁻¹) ≤ Finset.univ.sum (fun _ => threshold⁻¹) :=
      Finset.sum_le_sum (fun i _ => hinv i)
    have h2 : Finset.univ.sum (fun _ : Fin n => threshold⁻¹) = (n:Real) * threshold⁻¹ := by
      simp
    exact h2 ▸ h1
  have hSpos : 0 < Finset.univ.sum (fun i => (x i)⁻¹) := by
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    exact Finset.sum_pos (fun i _ => inv_pos.2 (hx i)) Finset.univ_nonempty
  have hge : threshold ≤ (n:Real) / Finset.univ.sum (fun i => (x i)⁻¹) := by
    rw [le_div_iff₀ hSpos]
    calc threshold * Finset.univ.sum (fun i => (x i)⁻¹)
        ≤ threshold * ((n:Real) * threshold⁻¹) := mul_le_mul_of_nonneg_left hS_le (le_of_lt ht)
      _ = (n:Real) * (threshold * threshold⁻¹) := by ring
      _ = (n:Real) := by rw [mul_inv_cancel₀ (ne_of_gt ht), mul_one]
  linarith

end Lutar.Innovations.Round5
