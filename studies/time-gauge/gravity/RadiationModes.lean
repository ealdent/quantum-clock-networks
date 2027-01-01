import RadiationBands

/-! Fourier orthogonality and the two-sided probability estimate on a unit interval. -/

noncomputable section

open Set MeasureTheory
open scoped ComplexConjugate

namespace Radiation

lemma mode_continuous (r : ℤ) : Continuous (mode r) := by
  unfold mode phase
  fun_prop

@[simp] lemma mode_zero (x : ℝ) : mode 0 x = 1 := by simp [mode]

@[simp] lemma norm_mode (r : ℤ) (x : ℝ) : ‖mode r x‖ = 1 := norm_phase _

lemma modes_pair (r s : ℤ) (x : ℝ) :
    conj (mode r x) * mode s x = mode (s - r) x := by
  unfold mode
  rw [phase_conj, ← phase_add]
  congr 1
  push_cast
  ring

/-- Integrate the complex character directly using the fundamental theorem of calculus. -/
theorem mode_integral (r : ℤ) :
    (∫ x in (0:ℝ)..1, mode r x) = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · simp [hr]
  rw [if_neg hr]
  let c : ℂ := ((-r : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    have hr' : ((-r : ℤ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hr
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero hr' (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have hform : mode r = fun x : ℝ => Complex.exp (c * x) := by
    ext x
    unfold mode phase c
    push_cast
    ring_nf
  have hd (x : ℝ) :
      HasDerivAt (fun y : ℝ => Complex.exp (c * y) / c) (Complex.exp (c * x)) x := by
    have hlin : HasDerivAt (fun y : ℝ => c * (y : ℂ)) c x := by
      simpa only [mul_one] using ((hasDerivAt_id (x : ℂ)).const_mul c).comp_ofReal
    simpa only [mul_div_cancel_right₀ _ hc] using hlin.cexp.div_const c
  rw [hform, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
  · have hturn : Complex.exp c = 1 := Complex.exp_int_mul_two_pi_mul_I (-r)
    simp [hturn]
  · rw [← hform]
    exact (mode_continuous r).intervalIntegrable _ _

theorem modes_orthogonal (r s : ℤ) :
    (∫ x in (0:ℝ)..1, conj (mode r x) * mode s x) = if s = r then 1 else 0 := by
  simp_rw [modes_pair, mode_integral, sub_eq_zero]

variable {n : ℕ}

/-- A finite linear combination in a continuous coordinate, with conjugated modes. -/
def series (q : Fin n → ℤ) (a : Fin n → ℂ) (x : ℝ) : ℂ :=
  ∑ i, conj (mode (q i) x) * a i

lemma series_continuous (q : Fin n → ℤ) (a : Fin n → ℂ) :
    Continuous (series q a) := by
  unfold series
  simp only [mode, phase]
  fun_prop

lemma series_coeff (q : Fin n → ℤ) (hq : Function.Injective q) (a : Fin n → ℂ)
    (j : Fin n) :
    (∫ x in (0:ℝ)..1, series q a x * mode (q j) x) = a j := by
  simp only [series, Finset.sum_mul]
  rw [intervalIntegral.integral_finset_sum]
  · rw [Finset.sum_eq_single j]
    · simp_rw [mul_right_comm _ (a j) (mode (q j) _)]
      rw [intervalIntegral.integral_mul_const, modes_orthogonal, if_pos rfl, one_mul]
    · intro i _ hij
      simp_rw [mul_right_comm _ (a i) (mode (q j) _)]
      rw [intervalIntegral.integral_mul_const, modes_orthogonal,
        if_neg (fun h => hij (hq h.symm)), zero_mul]
    · simp
  · intro i _
    exact (Continuous.mul ((mode_continuous _).star.mul continuous_const)
      (mode_continuous _)).intervalIntegrable _ _

theorem series_integral (q : Fin n → ℤ) (hq : Function.Injective q) (a : Fin n → ℂ) :
    (∫ x in (0:ℝ)..1, ‖series q a x‖ ^ 2) = ∑ i, ‖a i‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hc := ((series_continuous q a).norm.pow 2).intervalIntegrable
    (μ := volume) (0:ℝ) 1
  have hcast : ((∫ x in (0:ℝ)..1, ‖series q a x‖ ^ 2 : ℝ) : ℂ) =
      ∫ x in (0:ℝ)..1, ((‖series q a x‖ ^ 2 : ℝ) : ℂ) :=
    (Complex.ofRealCLM.intervalIntegral_comp_comm hc).symm
  rw [hcast, Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj]
  have hconj (x : ℝ) : conj (series q a x) = ∑ i, mode (q i) x * conj (a i) := by
    simp [series]
  simp_rw [hconj, Finset.mul_sum, ← mul_assoc]
  rw [intervalIntegral.integral_finset_sum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [intervalIntegral.integral_mul_const, series_coeff q hq a i]
  · intro i _
    exact (((series_continuous q a).mul (mode_continuous _)).mul
      continuous_const).intervalIntegrable _ _

/-- Jensen's inequality on a unit interval, proved by integrating a square. -/
theorem mean_sq_le (f : ℝ → ℂ) (hf : ContinuousOn f (Icc (0:ℝ) 1)) :
    ‖∫ x in (0:ℝ)..1, f x‖ ^ 2 ≤ ∫ x in (0:ℝ)..1, ‖f x‖ ^ 2 := by
  let b := ∫ x in (0:ℝ)..1, ‖f x‖
  have hu : ContinuousOn f (uIcc (0:ℝ) 1) := by simpa using hf
  have h₁ : IntervalIntegrable (fun x => ‖f x‖) volume 0 1 := hu.norm.intervalIntegrable
  have h₂ : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume 0 1 :=
    (hu.norm.pow 2).intervalIntegrable
  have h₃ : IntervalIntegrable (fun x => 2*b * ‖f x‖) volume 0 1 := h₁.const_mul _
  have hsq : 0 ≤ ∫ x in (0:ℝ)..1, (‖f x‖ ^ 2 - 2*b * ‖f x‖) + b^2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => by nlinarith [sq_nonneg (‖f x‖ - b)]
  rw [intervalIntegral.integral_add (h₂.sub h₃) intervalIntegrable_const,
    intervalIntegral.integral_sub h₂ h₃, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, one_smul] at hsq
  · have hle : ‖∫ x in (0:ℝ)..1, f x‖ ≤ b :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
    change 0 ≤ _ - 2*b*b + b^2 at hsq
    nlinarith

end Radiation

#print axioms Radiation.mode_integral
#print axioms Radiation.modes_orthogonal
#print axioms Radiation.series_integral
#print axioms Radiation.mean_sq_le
