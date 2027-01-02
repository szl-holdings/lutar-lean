/-
# TH13 — conditional concentration for one fixed risk

The arithmetic below uses the McAllester-style square-root bound. Its
statistical interpretation follows from Maurer (2004), Theorem 5
(https://arxiv.org/abs/cs/0411099), and binary Pinsker. For i.i.d. data,
n ≥ 8, loss in [0,1], a prior P on hypotheses fixed independently of the
sample and confidence 1 − δ, that result bounds the posterior-averaged
risk simultaneously for all posteriors Q. The complexity is KL(Q‖P).

The Lean wrapper takes a fixed risk statistic, a scalar kl ≥ 0 and an
explicit moment bound. A Chernoff argument gives a one-sided tail for
that statistic. This leaves the uniform PAC-Bayes theorem open. In
particular, the wrapper neither identifies kl with a divergence nor
justifies a posterior selected using the same sample.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Moments.Tilted
import Mathlib.Probability.Independence.Basic

namespace Lutar.PACBayes

open Real MeasureTheory ProbabilityTheory

/-!
## Arithmetic core (fully proved, no sorry)
-/

noncomputable def pacBayesBound
    (empiricalLoss : ℝ) (kl : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  empiricalLoss + Real.sqrt ((kl + Real.log (2 * Real.sqrt n / δ)) / (2 * n))

theorem pacBayesBound_mono_kl
    (empiricalLoss : ℝ) (kl₁ kl₂ : ℝ) (n : ℕ) (δ : ℝ)
    (hn : 0 < n) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hkl : kl₁ ≤ kl₂) :
    pacBayesBound empiricalLoss kl₁ n δ ≤ pacBayesBound empiricalLoss kl₂ n δ := by
  unfold pacBayesBound
  have h2n : (0:ℝ) < 2 * n := by
    have : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    linarith
  have h_div : (kl₁ + Real.log (2 * Real.sqrt n / δ)) / (2 * n)
             ≤ (kl₂ + Real.log (2 * Real.sqrt n / δ)) / (2 * n) := by
    exact div_le_div_of_nonneg_right (by linarith) h2n.le
  linarith [Real.sqrt_le_sqrt h_div]

theorem pacBayes_inequality_form
    (empiricalLoss expectedLoss kl : ℝ) (n : ℕ) (δ : ℝ)
    (hn : 0 < n) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hkl_nn : 0 ≤ kl)
    (h_excess : expectedLoss - empiricalLoss
                ≤ Real.sqrt ((kl + Real.log (2 * Real.sqrt n / δ)) / (2 * n))) :
    expectedLoss ≤ pacBayesBound empiricalLoss kl n δ := by
  unfold pacBayesBound; linarith

theorem pacBayesBound_nonvacuous_iff
    (kl : ℝ) (n : ℕ) (δ : ℝ)
    (hn : 0 < n) (hkl_nn : 0 ≤ kl)
    (h_log_nn : 0 ≤ Real.log (2 * Real.sqrt n / δ)) :
    pacBayesBound 0 kl n δ < 1 ↔
    (kl + Real.log (2 * Real.sqrt n / δ)) / (2 * n) < 1 := by
  unfold pacBayesBound
  have h2n_pos : (0:ℝ) < 2 * n := by
    have : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
    linarith
  have h_arg_nn : 0 ≤ (kl + Real.log (2 * Real.sqrt n / δ)) / (2 * n) :=
    div_nonneg (by linarith) (le_of_lt h2n_pos)
  rw [zero_add]
  constructor
  · intro h
    have h1 := (Real.sqrt_lt h_arg_nn zero_le_one).mp h
    simpa using h1
  · intro h
    apply (Real.sqrt_lt h_arg_nn zero_le_one).mpr
    simpa using h

theorem governanceHead_PACBayes_bound
    (empiricalLoss kl : ℝ) (n : ℕ) (δ : ℝ)
    (hn : 0 < n) (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    (hkl_nn : 0 ≤ kl) (h_emp_nn : 0 ≤ empiricalLoss) :
    0 ≤ pacBayesBound empiricalLoss kl n δ := by
  unfold pacBayesBound
  linarith [Real.sqrt_nonneg ((kl + Real.log (2 * Real.sqrt n / δ)) / (2 * n))]

/-!
## Section XII G5 -- Probabilistic wrapper via MeasureTheory.ProbabilityMeasure
-/

section ProbabilisticWrapper

variable {Z : Type*} [MeasurableSpace Z]

noncomputable def slack (kl : ℝ) (n : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt ((kl + Real.log (2 * Real.sqrt n / δ)) / (2 * n))

theorem pacBayesBound_eq_add_slack (empR kl δ : ℝ) (n : ℕ) :
    pacBayesBound empR kl n δ = empR + slack kl n δ := by
  simp only [pacBayesBound, slack]

def badEvent {n : ℕ}
    (empiricalRisk : (Fin n → Z) → ℝ)
    (expectedRisk kl δ : ℝ) : Set (Fin n → Z) :=
  {S | expectedRisk - empiricalRisk S > slack kl n δ}

theorem badEvent_measurable {n : ℕ}
    (empiricalRisk : (Fin n → Z) → ℝ)
    (expectedRisk kl δ : ℝ)
    (h_meas : Measurable empiricalRisk) :
    MeasurableSet (badEvent empiricalRisk expectedRisk kl δ) :=
  measurableSet_lt measurable_const (h_meas.const_sub expectedRisk)

/-- The caller must establish this moment bound for the given gap.
    Hoeffding's lemma and independence give this scale for the mean of
    n independent [0,1] losses centered at their expectation. Boundedness
    of an arbitrary statistic alone gives no such guarantee. -/
def MomentSubGaussian {n : ℕ} (D : Measure Z) [IsProbabilityMeasure D]
    (empiricalRisk : (Fin n → Z) → ℝ) (expectedRisk : ℝ) : Prop :=
  ∀ t : ℝ, (Measure.pi (fun _ : Fin n => D))[fun S =>
      Real.exp (t * (expectedRisk - empiricalRisk S))]
    ≤ Real.exp (t ^ 2 / (8 * (n : ℝ)))

/-- The former assumption fails already at n = 1 with a constant unit gap.
    The empirical risk is measurable and the absolute gap is bounded by one. -/
theorem constant_one_gap_fails_moment_bound
    (D : Measure Z) [IsProbabilityMeasure D] :
    ¬ MomentSubGaussian (n := 1) D (fun _ => 0) 1 := by
  intro h
  have h1 : Real.exp 1 ≤ Real.exp (1 / 8) := by
    simpa [integral_const] using h 1
  have := Real.exp_le_exp.mp h1
  norm_num at this

/-- The Chernoff tail estimate uses the supplied MGF bound at t = 4nε.
    Boundedness and measurability give integrability. -/
theorem chernoff_bad_event_le_delta {n : ℕ} (hn : 0 < n)
    (D : Measure Z) [IsProbabilityMeasure D]
    (empiricalRisk : (Fin n → Z) → ℝ)
    (expectedRisk kl δ : ℝ)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hkl_nn : 0 ≤ kl)
    (h_meas : Measurable empiricalRisk)
    (h_bounded : ∀ S : Fin n → Z, |expectedRisk - empiricalRisk S| ≤ 1)
    (h_slack_pos : 0 < slack kl n δ)
    (h_moment : MomentSubGaussian D empiricalRisk expectedRisk) :
    ((Measure.pi (fun _ : Fin n => D)) (badEvent empiricalRisk expectedRisk kl δ)).toReal
    ≤ δ := by
  set μ : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n => D)
  haveI : IsProbabilityMeasure μ := inferInstance
  set ε := slack kl n δ
  set t := 4 * (n : ℝ) * ε
  have ht_nn : (0 : ℝ) ≤ t :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (le_of_lt h_slack_pos)
  have hbad_le_ge :
      (μ (badEvent empiricalRisk expectedRisk kl δ)).toReal ≤
      (μ {S | ε ≤ expectedRisk - empiricalRisk S}).toReal :=
    ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _) |>.mpr
      (measure_mono (fun S hS => show ε ≤ expectedRisk - empiricalRisk S from le_of_lt hS))
  have h_int : Integrable (fun S : Fin n → Z =>
      Real.exp (t * (expectedRisk - empiricalRisk S))) μ := by
    have hm : Measurable (fun S : Fin n -> Z => Real.exp (t * (expectedRisk - empiricalRisk S))) :=
      Real.measurable_exp.comp ((h_meas.const_sub expectedRisk).const_mul t)
    refine Integrable.mono' (integrable_const (Real.exp t)) hm.aestronglyMeasurable
      (ae_of_all _ (fun S => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr
      (mul_le_of_le_one_right ht_nn ((le_abs_self _).trans (h_bounded S)))
  have hchernoff :
      (μ {S | ε ≤ expectedRisk - empiricalRisk S}).toReal ≤
      Real.exp (-t * ε) * mgf (fun S => expectedRisk - empiricalRisk S) μ t :=
    measure_ge_le_exp_mul_mgf ε ht_nn h_int
  have hmgf :
      mgf (fun S => expectedRisk - empiricalRisk S) μ t ≤
      Real.exp (t ^ 2 / (8 * (n : ℝ))) :=
    h_moment t
  have hge_le_exp :
      (μ {S | ε ≤ expectedRisk - empiricalRisk S}).toReal ≤
      Real.exp (-t * ε + t ^ 2 / (8 * (n : ℝ))) :=
    hchernoff.trans
      ((mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans_eq
        (Real.exp_add (-t * ε) _).symm)
  have hexp_le_delta : Real.exp (-t * ε + t ^ 2 / (8 * (n : ℝ))) ≤ δ := by
    have hε_def : ε = slack kl n δ := rfl
    have ht_def : t = 4 * (n : Real) * ε := rfl
    have hn_pos : (0 : Real) < (n : Real) := by exact_mod_cast hn
    have hn0 := hn_pos.ne'
    have hn1 : (1 : Real) <= (n : Real) := by exact_mod_cast hn
    have hsqrt1 : (1 : Real) <= Real.sqrt (n : Real) := by
      have h := Real.sqrt_le_sqrt hn1
      rwa [Real.sqrt_one] at h
    have h2s_pos : (0 : Real) < 2 * Real.sqrt (n : Real) := by linarith
    have hsplit : Real.log (2 * Real.sqrt (n : Real) / δ) =
        Real.log (2 * Real.sqrt (n : Real)) - Real.log δ :=
      Real.log_div h2s_pos.ne' hδ_pos.ne'
    have h2s : 0 <= Real.log (2 * Real.sqrt (n : Real)) := Real.log_nonneg (by linarith)
    have hlogD : Real.log δ < 0 := Real.log_neg hδ_pos hδ_lt1
    have hA_nn : 0 <= kl + Real.log (2 * Real.sqrt (n : Real) / δ) := by linarith
    have hε2 : ε ^ 2 = (kl + Real.log (2 * Real.sqrt (n : Real) / δ)) / (2 * (n : Real)) := by
      rw [hε_def, slack, Real.sq_sqrt (div_nonneg hA_nn (by positivity))]
    have hexp_eq : -t * ε + t ^ 2 / (8 * (n : Real)) =
        -(kl + Real.log (2 * Real.sqrt (n : Real) / δ)) := by
      rw [ht_def]
      have h1 : -(4 * (n : Real) * ε) * ε + (4 * (n : Real) * ε) ^ 2 / (8 * (n : Real))
          = -(2 * (n : Real)) * ε ^ 2 := by
        first | (field_simp; ring) | field_simp
      rw [h1, hε2]
      first | (field_simp; ring) | field_simp
    rw [hexp_eq]
    calc Real.exp (-(kl + Real.log (2 * Real.sqrt (n : Real) / δ)))
        <= Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := Real.exp_log hδ_pos
  linarith [hbad_le_ge, hge_le_exp, hexp_le_delta]

/-- With probability at least 1 − δ the supplied risk gap is at most
    slack kl n δ. The conclusion is conditional on a proof of the moment
    estimate for that gap, with no quantifier over posteriors. -/
theorem th13_pacBayes_probabilistic_wrapper {n : ℕ} (hn : 0 < n)
    (D : Measure Z) [IsProbabilityMeasure D]
    (empiricalRisk : (Fin n → Z) → ℝ)
    (expectedRisk kl δ : ℝ)
    (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1) (hkl_nn : 0 ≤ kl)
    (h_meas : Measurable empiricalRisk)
    (h_bounded : ∀ S : Fin n → Z, |expectedRisk - empiricalRisk S| ≤ 1)
    (h_slack_pos : 0 < slack kl n δ)
    (h_moment : MomentSubGaussian D empiricalRisk expectedRisk) :
    ENNReal.ofReal (1 - δ) ≤
    (Measure.pi (fun _ : Fin n => D)) ((badEvent empiricalRisk expectedRisk kl δ)ᶜ) := by
  set μ : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n => D)
  haveI : IsProbabilityMeasure μ := inferInstance
  have hmeas_bad : MeasurableSet (badEvent empiricalRisk expectedRisk kl δ) :=
    badEvent_measurable empiricalRisk expectedRisk kl δ h_meas
  have hbad_le_delta :
      (μ (badEvent empiricalRisk expectedRisk kl δ)).toReal ≤ δ :=
    chernoff_bad_event_le_delta hn D empiricalRisk expectedRisk kl δ
      hδ_pos hδ_lt1 hkl_nn h_meas h_bounded h_slack_pos h_moment
  rw [MeasureTheory.measure_compl hmeas_bad (measure_ne_top μ _), measure_univ]
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)]
  rw [ENNReal.toReal_sub_of_le
    prob_le_one ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one]
  linarith

/-- One-sided Hoeffding tail from the given MGF estimate at t = 4nε.
    The event here is expectedRisk − empiricalRisk ≥ ε. -/
theorem hoeffding_mgf_tail_bound {n : ℕ} (hn : 0 < n)
    (D : Measure Z) [IsProbabilityMeasure D]
    (empiricalRisk : (Fin n → Z) → ℝ)
    (expectedRisk : ℝ)
    (h_meas : Measurable empiricalRisk)
    (h_bounded : ∀ S : Fin n → Z, |expectedRisk - empiricalRisk S| ≤ 1)
    (h_moment : MomentSubGaussian D empiricalRisk expectedRisk)
    (ε : ℝ) (hε : 0 ≤ ε)
    (h_int : ∀ (t : ℝ),
        Integrable (fun S : Fin n → Z =>
            Real.exp (t * (expectedRisk - empiricalRisk S)))
          (Measure.pi (fun _ : Fin n => D))) :
    let μ : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n => D)
    let excess := fun S : Fin n → Z ↦ expectedRisk - empiricalRisk S
    (μ {S | ε ≤ excess S}).toReal ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  intro μ excess
  -- Optimal Chernoff parameter t* = 4nε
  set t_star := 4 * (n : ℝ) * ε
  have ht_star_nn : (0 : ℝ) ≤ t_star :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hε
  -- Step 1: Chernoff's inequality
  have hchernoff :
      (μ {S | ε ≤ excess S}).toReal ≤
      Real.exp (-t_star * ε) * mgf excess μ t_star :=
    measure_ge_le_exp_mul_mgf ε ht_star_nn (h_int t_star)
  -- Step 2: MGF bound from MomentSubGaussian
  have hmgf :
      mgf excess μ t_star ≤ Real.exp (t_star ^ 2 / (8 * (n : ℝ))) :=
    h_moment t_star
  -- Step 3: Combine
  have hcombined :
      (μ {S | ε ≤ excess S}).toReal ≤
      Real.exp (-t_star * ε + t_star ^ 2 / (8 * (n : ℝ))) :=
    hchernoff.trans
      ((mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans_eq
        (Real.exp_add (-t_star * ε) _).symm)
  -- Step 4: Simplify exponent at t* = 4nε:
  --   -4nε^2 + (4nε)^2/(8n) = -4nε^2 + 16n^2ε^2/(8n) = -4nε^2 + 2nε^2 = -2nε^2
  have hexp_eq :
      Real.exp (-t_star * ε + t_star ^ 2 / (8 * (n : ℝ))) =
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
    congr 1
    simp only [t_star]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    field_simp
    ring
  linarith [hcombined.trans_eq hexp_eq]

/-- Evaluating the MGF at t = √(2n) gives an upper bound of exp(1/4).
    The historical name refers to the scale. A ψ₂ norm bound would
    require control of an exponential of the squared gap. -/
theorem sub_gaussian_implies_psi2_bound {n : ℕ} (hn : 0 < n)
    (D : Measure Z) [IsProbabilityMeasure D]
    (empiricalRisk : (Fin n → Z) → ℝ)
    (expectedRisk : ℝ)
    (h_meas : Measurable empiricalRisk)
    (h_bounded : ∀ S : Fin n → Z, |expectedRisk - empiricalRisk S| ≤ 1)
    (h_moment : MomentSubGaussian D empiricalRisk expectedRisk) :
    let μ : Measure (Fin n → Z) := Measure.pi (fun _ : Fin n => D)
    let excess := fun S : Fin n → Z ↦ expectedRisk - empiricalRisk S
    let t_psi2 := Real.sqrt (2 * (n : ℝ))
    μ[fun S => Real.exp (t_psi2 * excess S)] ≤ Real.exp (1 / 4) := by
  intro μ excess t_psi2
  -- Apply MomentSubGaussian at t = sqrt(2n)
  have h_mgf := h_moment t_psi2
  -- Show (sqrt(2n))^2 / (8n) = 1/4:
  --   sq_sqrt (2n) = 2n, then 2n/(8n) = 1/4.
  convert h_mgf using 2
  simp only [t_psi2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.sq_sqrt (by linarith)]
  field_simp
  ring

#print axioms constant_one_gap_fails_moment_bound
#print axioms chernoff_bad_event_le_delta
#print axioms th13_pacBayes_probabilistic_wrapper
#print axioms hoeffding_mgf_tail_bound
#print axioms sub_gaussian_implies_psi2_bound

end ProbabilisticWrapper

end Lutar.PACBayes
