import TorusSharpBase

/-! # Lower bounds for Gaussian moments at a Lipschitz peak -/

noncomputable section
namespace ADM.Quantum.Sharp
open MeasureTheory Set
open scoped NNReal Real

variable {F : ℝ → ℝ} {K : ℝ≥0} {t₀ : ℝ}

theorem integrable_power (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (n : ℕ) : Integrable (fun t => F t ^ n * gauss t ^ 2) := by
  have hg : Integrable (fun t => gauss t ^ 2) := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      ((Real.sqrt (Real.sqrt (2 * π)))⁻¹ ^ 2)).congr ?_
    filter_upwards with t
    rw [gauss, mul_pow, sq (Real.exp _), ← Real.exp_add,
      show -(t ^ 2) / 4 + -(t ^ 2) / 4 = -(1 / 2 : ℝ) * t ^ 2 by ring]
  refine hg.bdd_mul (hF.pow n).aestronglyMeasurable ⟨1, fun t => ?_⟩
  rw [Real.norm_of_nonneg (pow_nonneg (h0 t) n)]
  exact pow_le_one₀ (h0 t) (h1 t)

theorem moment_antitone (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) :
    Antitone (fun n : ℕ => ∫ t : ℝ, F t ^ n * gauss t ^ 2) := by
  intro m n hmn
  exact integral_mono (integrable_power hF h0 h1 n) (integrable_power hF h0 h1 m)
    (fun t => mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (h0 t) (h1 t) hmn)
      (sq_nonneg _))

/-- On the shrinking interval, Bernoulli's inequality bounds every power below by half. -/
private theorem peak_power (hF : LipschitzWith K F) (h0 : ∀ t, 0 ≤ F t)
    (h1 : ∀ t, F t ≤ 1) (ht : F t₀ = 1) {δ : ℝ} (hK : (K : ℝ) * δ ≤ 1 / 2)
    (n : ℕ) {t : ℝ} (hx : t ∈ Icc t₀ (t₀ + δ / ((n : ℝ) + 1))) :
    1 / 2 ≤ F t ^ n := by
  have hdist := hF.dist_le_mul t₀ t
  rw [ht, Real.dist_eq, Real.dist_eq, abs_sub_comm t₀ t,
    abs_of_nonneg (sub_nonneg.mpr hx.1)] at hdist
  have hwidth : (t - t₀) * ((n : ℝ) + 1) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (by linarith only [hx.2])
  have hloss : (1 - F t) * ((n : ℝ) + 1) ≤ 1 / 2 := calc
    _ ≤ (K : ℝ) * (t - t₀) * ((n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hdist) (by positivity)
    _ ≤ (K : ℝ) * δ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hwidth K.coe_nonneg
    _ ≤ _ := hK
  exact le_trans (by linarith only [hloss, h1 t])
    (one_add_mul_sub_le_pow (show -1 ≤ F t by linarith only [h0 t]) n)

/-- At a Lipschitz peak the Gaussian moments have an inverse-linear lower bound. -/
theorem peak_moments (hF : LipschitzWith K F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ht : F t₀ = 1) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * (∫ t : ℝ, F t ^ n * gauss t ^ 2) ≤ C := by
  rintro ⟨C, hC⟩
  let δ : ℝ := (1 / 2) / ((K : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hK : (K : ℝ) * δ ≤ 1 / 2 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hg : Continuous (fun t => gauss t ^ 2) := by unfold gauss; fun_prop
  obtain ⟨x, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show t₀ ≤ t₀ + δ by linarith)) hg.continuousOn
  let c := (1 / 2 : ℝ) * gauss x ^ 2
  have hc : 0 < c * δ := mul_pos (mul_pos (by norm_num) (pow_pos (gauss_pos x) 2)) hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (c * δ))
  have hlarge : C < ((n : ℝ) + 1) * (c * δ) :=
    (div_lt_iff₀ hc).mp (hn.trans (lt_add_one _))
  have hi := integrable_power hF.continuous h0 h1 n
  have hlow (t : ℝ) (h : t ∈ Icc t₀ (t₀ + δ / ((n : ℝ) + 1))) :
      c ≤ F t ^ n * gauss t ^ 2 := by
    have hwidth : δ / ((n : ℝ) + 1) ≤ δ :=
      div_le_self hδ.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hsub : t ∈ Icc t₀ (t₀ + δ) :=
      ⟨h.1, h.2.trans (add_le_add le_rfl hwidth)⟩
    exact mul_le_mul (peak_power hF h0 h1 ht hK n h) (isMinOn_iff.mp hmin t hsub)
      (sq_nonneg _) (pow_nonneg (h0 t) n)
  have hmass := (setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne hlow
    hi.integrableOn).trans (setIntegral_le_integral hi (Filter.Eventually.of_forall
      (fun t => mul_nonneg (pow_nonneg (h0 t) n) (sq_nonneg _))))
  rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right (by positivity)),
    add_sub_cancel_left] at hmass
  apply (hC n).not_gt
  calc
    C < ((n : ℝ) + 1) * (c * δ) := hlarge
    _ = ((n : ℝ) + 1) ^ 2 * (c * (δ / ((n : ℝ) + 1))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (sq_nonneg _)

#print axioms integrable_power
#print axioms moment_antitone
#print axioms peak_power
#print axioms peak_moments

end ADM.Quantum.Sharp
