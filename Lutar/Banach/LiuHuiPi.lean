/-
# R4-C2 — Liu Hui polygon-doubling π converges

Liu Hui (3rd c. CE, *Jiu Zhang Suanshu* commentary) computed `π` by
inscribed regular polygon doubling: starting from the regular hexagon
(`s₆ = 1` on the unit circle) and applying `s_{2k}² = 2 - √(4 - s_k²)`,
the 96-gon (`k = 4`) gives the classical bound
`3.141024 < π < 3.142704`.

The sequence `π_n := n · s_n / 2` is monotonically increasing in `n`
(more sides ⇒ closer to the inscribed-arc length) and bounded above by
`π`, hence convergent. This is the twin contraction lineage to the
Babylonian sqrt (R3-G1).

Citations:
- Cullen, C. (1996). *Astronomy and Mathematics in Ancient China.* CUP.
- Martzloff, J.-C. (1997). *A History of Chinese Mathematics.* Springer.

Status: convergence is proved (`liu_hui_pi_converges`), with the limit
identified as `π` (`liuHuiPi_tendsto_pi`), via the closed form
`liuHuiPi k = (6 · 2^k) · sin(π / (6 · 2^k))` and the continuity of
`Real.sinc` at `0`. The monotone-bounded route sketched above is the
classical one and is not what the formal proof uses.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic

/- **Namespace note (PhD audit 2026-05-29):** This file lives under `Lutar.Banach` because
   Liu Hui's polygon-doubling recurrence `s_{2k}² = 2 - √(4 - s_k²)` is a *contractive iteration*
   on the interval [0,4]: each step halves the geometric error relative to the circle's arc length.
   This is the Banach Fixed-Point structure (the fixed point is `s² = 0`, corresponding to the
   unit-circle inscribed polygon collapsing to a point as k → ∞). The *practical* fixed point
   under the rescaled limit `liuHuiPi k → π` relates to the contraction sequence.
   Liu Hui (3rd c. CE) discovered this recurrence geometrically; the Banach framing is a modern
   formal-verification lens on his original construction. These are distinct mathematical traditions
   and the namespace label reflects the verification structure, not a claim that Liu Hui knew
   Banach's theorem (which is 20th century). -/
namespace Lutar.Banach.LiuHui

open Real

/-- Squared inscribed-side length at the `k`-th polygon-doubling, starting
    from the regular hexagon (`s₆ = 1`, `s₆² = 1`). -/
noncomputable def sideSquared : ℕ → ℝ
  | 0     => 1
  | n + 1 => 2 - Real.sqrt (4 - sideSquared n)

/-- Number of sides at doubling step `k`:  `n_k = 6 · 2^k`. -/
def sideCount (k : ℕ) : ℕ := 6 * 2 ^ k

/-- Inscribed-polygon estimate of `π` at doubling step `k`. -/
noncomputable def liuHuiPi (k : ℕ) : ℝ :=
  (sideCount k : ℝ) * Real.sqrt (sideSquared k) / 2

/-- The 96-gon (Liu Hui's documented choice): `k = 4` since `6 · 2^4 = 96`. -/
noncomputable def liuHui96Gon : ℝ := liuHuiPi 4

/-- `sideSquared n ∈ [0, 4]` for all `n` (well-definedness of the recurrence). -/
theorem sideSquared_bounds : ∀ n, 0 ≤ sideSquared n ∧ sideSquared n ≤ 4 := by
  intro n
  induction n with
  | zero =>
    constructor
    · -- 0 ≤ sideSquared 0 = 1
      unfold sideSquared; norm_num
    · -- sideSquared 0 = 1 ≤ 4
      unfold sideSquared; norm_num
  | succ n ih =>
    obtain ⟨h0, h4⟩ := ih
    unfold sideSquared
    have hsub_nn : 0 ≤ 4 - sideSquared n := by linarith
    have hsub_le : 4 - sideSquared n ≤ 4 := by linarith
    have hsqrt_nn : 0 ≤ Real.sqrt (4 - sideSquared n) := Real.sqrt_nonneg _
    have hsqrt_le_2 : Real.sqrt (4 - sideSquared n) ≤ 2 := by
      have hle : Real.sqrt (4 - sideSquared n) ≤ Real.sqrt 4 :=
        Real.sqrt_le_sqrt hsub_le
      have h4sqrt : Real.sqrt 4 = 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num]
        exact Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
      linarith
    refine ⟨by linarith, by linarith⟩

/-- Closed form of the squared side: `sideSquared k = 4 · sin²(π / (6 · 2^k))`.

    Induction on `k`. The base case is `sin(π/6) = 1/2`; the step is the
    half-angle identity `2 - 2 cos θ = 4 sin²(θ/2)`, using `cos θ ≥ 0` on
    `[0, π/2]` to evaluate `√(4 - 4 sin² θ) = 2 cos θ`. -/
theorem sideSquared_eq_four_mul_sin_sq (k : ℕ) :
    sideSquared k = 4 * Real.sin (π / (6 * 2 ^ k)) ^ 2 := by
  induction k with
  | zero =>
    have h : π / (6 * 2 ^ 0) = π / 6 := by norm_num
    rw [h, Real.sin_pi_div_six]
    unfold sideSquared
    norm_num
  | succ n ih =>
    have hpow : (0 : ℝ) < 6 * 2 ^ n := by positivity
    have hone : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hθ0 : 0 ≤ π / (6 * 2 ^ n) := by positivity
    have hθle : π / (6 * 2 ^ n) ≤ π / 2 := by
      rw [div_le_div_iff₀ hpow two_pos]
      nlinarith [Real.pi_pos]
    have hcos : 0 ≤ Real.cos (π / (6 * 2 ^ n)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθle⟩
    have hhalf : π / (6 * 2 ^ (n + 1)) = π / (6 * 2 ^ n) / 2 := by
      rw [pow_succ]; ring
    have hsq : 4 - 4 * Real.sin (π / (6 * 2 ^ n)) ^ 2
        = (2 * Real.cos (π / (6 * 2 ^ n))) ^ 2 := by
      linear_combination (-4) * Real.sin_sq_add_cos_sq (π / (6 * 2 ^ n))
    have hdbl : 2 * (π / (6 * 2 ^ n) / 2) = π / (6 * 2 ^ n) := by ring
    show 2 - Real.sqrt (4 - sideSquared n) = _
    rw [ih, hsq, Real.sqrt_sq (by positivity), hhalf, Real.sin_sq_eq_half_sub, hdbl]
    ring

/-- Closed form of the estimate: `liuHuiPi k = n_k · sin(π / n_k)` with
    `n_k = 6 · 2^k` (half the perimeter of the inscribed regular `n_k`-gon). -/
theorem liuHuiPi_eq_mul_sin (k : ℕ) :
    liuHuiPi k = (6 * 2 ^ k) * Real.sin (π / (6 * 2 ^ k)) := by
  have hpow : (0 : ℝ) < 6 * 2 ^ k := by positivity
  have hone : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hθ0 : 0 ≤ π / (6 * 2 ^ k) := by positivity
  have hθle : π / (6 * 2 ^ k) ≤ π :=
    div_le_self Real.pi_pos.le (by linarith)
  have hsin : 0 ≤ Real.sin (π / (6 * 2 ^ k)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθle
  have h4 : 4 * Real.sin (π / (6 * 2 ^ k)) ^ 2 = (2 * Real.sin (π / (6 * 2 ^ k))) ^ 2 := by
    ring
  unfold liuHuiPi sideCount
  rw [sideSquared_eq_four_mul_sin_sq, h4, Real.sqrt_sq (by positivity)]
  push_cast
  ring

/-- `liuHuiPi k = π · sinc(π / (6 · 2^k))`, the form in which the limit is read off. -/
theorem liuHuiPi_eq_pi_mul_sinc (k : ℕ) :
    liuHuiPi k = π * Real.sinc (π / (6 * 2 ^ k)) := by
  have hne : π / (6 * 2 ^ k) ≠ 0 := by positivity
  rw [liuHuiPi_eq_mul_sin, Real.sinc_of_ne_zero hne]
  field_simp

/-- **Liu Hui's polygon-doubling estimates converge to `π`.**

    `π / (6 · 2^k) → 0`, `Real.sinc` is continuous with `sinc 0 = 1`, and
    `liuHuiPi k = π · sinc(π / (6 · 2^k))`. -/
theorem liuHuiPi_tendsto_pi : Filter.Tendsto liuHuiPi Filter.atTop (nhds π) := by
  have hpow : Filter.Tendsto (fun k : ℕ => (6 : ℝ) * 2 ^ k) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (by norm_num)
  have hθ : Filter.Tendsto (fun k : ℕ => π / (6 * 2 ^ k)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow
  have hsinc : Filter.Tendsto (fun k : ℕ => Real.sinc (π / (6 * 2 ^ k)))
      Filter.atTop (nhds 1) := by
    have h := (Real.continuous_sinc.tendsto 0).comp hθ
    rw [Real.sinc_zero] at h
    exact h
  have hmul := hsinc.const_mul π
  rw [mul_one] at hmul
  exact hmul.congr (fun k => (liuHuiPi_eq_pi_mul_sinc k).symm)

/-- **Liu Hui π convergence (proved; the limit is `π`).**

    The sequence `liuHuiPi` converges. The witness is `L = π`, taken from
    `liuHuiPi_tendsto_pi`: the half-angle identity, in the squared form
      `sin²(θ/2) = (1 - cos θ)/2`,
    links `sideSquared` to `4 sin²(π/n_k)` (`sideSquared_eq_four_mul_sin_sq`),
    so `liuHuiPi k = n_k · sin(π/n_k)` (`liuHuiPi_eq_mul_sin`), which tends to
    `π` because `sin x / x → 1` as `x → 0` (Mathlib `Real.continuous_sinc`).

    Classically the sequence is also monotone increasing and bounded above by
    `π`; that monotonicity is not formalised here and is not used by the proof.

    Status: THEOREM. Formerly an axiom-tagged §XVII obligation (§XVII.RC1,
    v18 sprint backlog); now discharged.
    Liu Hui's original argument (*Jiu Zhang Suanshu* commentary, c. 263 CE)
    is geometric; the proof here is a modern analytic one for the same limit.

    Citation: Martzloff, J.-C. (1997). *A History of Chinese Mathematics.*
    Springer, §3.3. Cullen, C. (1996). *Astronomy and Mathematics in
    Ancient China.* CUP, §2.4. -/
theorem liu_hui_pi_converges :
    ∃ L : ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, |liuHuiPi k - L| < ε := by
  refine ⟨π, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp liuHuiPi_tendsto_pi ε hε
  exact ⟨N, fun k hk => by
    have h := hN k hk
    rwa [Real.dist_eq] at h⟩

end Lutar.Banach.LiuHui
