import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Hilbert's inequality for a list of vectors: the sum of the products of different vectors, each divided by the distance of their places in the list, is not larger than `π` times the sum of the squares of the lengths. -/
namespace Hilbert
open Finset intervalIntegral
open scoped InnerProductSpace ComplexConjugate

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]

theorem wave_deriv (m : ℤ) (θ : ℝ) : HasDerivAt (fun θ : ℝ => Complex.exp (m * Complex.I * θ)) (m * Complex.I * Complex.exp (m * Complex.I * θ)) θ := by
  have h : HasDerivAt (fun θ : ℝ => (m * Complex.I * θ : ℂ)) (m * Complex.I) θ := by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (m * Complex.I : ℂ)
  simpa [mul_comm] using h.cexp

theorem wave_end (m : ℤ) : Complex.exp (m * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
  rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩

theorem whole (m : ℤ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (m * Complex.I * θ) = if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp
  · have c : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have d : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun θ : ℝ => ((m : ℂ) * Complex.I)⁻¹ * Complex.exp (m * Complex.I * θ)) (Complex.exp (m * Complex.I * θ)) θ := fun θ _ => by
      have := (wave_deriv m θ).const_mul ((m : ℂ) * Complex.I)⁻¹
      rwa [← mul_assoc, inv_mul_cancel₀ c, one_mul] at this
    rw [integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _), wave_end]
    simp

theorem slope (m : ℤ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), ((θ - Real.pi : ℝ) : ℂ) * Complex.exp (m * Complex.I * θ) = if m = 0 then (0 : ℂ) else 2 * Real.pi / (m * Complex.I) := by
  split_ifs with h
  · subst h
    have d : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun θ : ℝ => (((θ - Real.pi) ^ 2 / 2 : ℝ) : ℂ)) (((θ - Real.pi : ℝ) : ℂ) * Complex.exp ((0 : ℤ) * Complex.I * θ)) θ := fun θ _ => by
      have e : HasDerivAt (fun θ : ℝ => (θ - Real.pi) ^ 2 / 2) (θ - Real.pi) θ := by
        have := (((hasDerivAt_id θ).sub_const Real.pi).pow 2).div_const 2
        convert this using 1
        simp
      simpa using e.ofReal_comp
    rw [integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _), ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
    ring
  · have c : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    set a := (m : ℂ) * Complex.I with ha
    have d : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun θ : ℝ => (((θ - Real.pi : ℝ) : ℂ) * a⁻¹ - a⁻¹ * a⁻¹) * Complex.exp (a * θ)) (((θ - Real.pi : ℝ) : ℂ) * Complex.exp (a * θ)) θ := fun θ _ => by
      have e : HasDerivAt (fun θ : ℝ => ((θ - Real.pi : ℝ) : ℂ) * a⁻¹ - a⁻¹ * a⁻¹) (1 * a⁻¹) θ := by
        have := (((hasDerivAt_id θ).sub_const Real.pi).ofReal_comp.mul_const a⁻¹).sub_const (a⁻¹ * a⁻¹)
        simpa using this
      have := e.mul (wave_deriv m θ)
      rw [← ha] at this
      convert this using 1
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _), wave_end]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    push_cast
    field_simp
    ring

/-- The sum of the products of different vectors, divided by their distance in the list. -/
noncomputable def skew (M : ℕ) (x : ℕ → J) : ℂ := ∑ j ∈ range M, ∑ k ∈ range M, (if j = k then 0 else 1 / (((k : ℂ) - j) * Complex.I)) * ⟪x j, x k⟫_ℂ

/-- The vectors turned by phases and added. -/
noncomputable def fan (M : ℕ) (x : ℕ → J) (θ : ℝ) : J := ∑ k ∈ range M, Complex.exp (((k : ℤ) : ℂ) * Complex.I * θ) • x k

theorem fan_sq (M : ℕ) (x : ℕ → J) (θ : ℝ) : ((‖fan M x θ‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ range M, ∑ k ∈ range M, Complex.exp (((k - j : ℤ) : ℂ) * Complex.I * θ) * ⟪x j, x k⟫_ℂ := by
  have : ((‖fan M x θ‖ ^ 2 : ℝ) : ℂ) = ⟪fan M x θ, fan M x θ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [this]
  unfold fan
  rw [sum_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  push_cast; ring

theorem fan_cont (M : ℕ) (x : ℕ → J) : Continuous (fan M x) := by unfold fan; fun_prop

theorem fan_whole (M : ℕ) (x : ℕ → J) : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖fan M x θ‖ ^ 2 = 2 * Real.pi * ∑ k ∈ range M, ‖x k‖ ^ 2 := by
  have h : ((∫ θ in (0 : ℝ)..(2 * Real.pi), ‖fan M x θ‖ ^ 2 : ℝ) : ℂ) = ((2 * Real.pi * ∑ k ∈ range M, ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_ofReal]
    simp only [fan_sq]
    rw [integral_finset_sum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [integral_finset_sum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    rw [sum_eq_single j]
    · rw [integral_mul_const, whole, if_pos (sub_self _), inner_self_eq_norm_sq_to_K]; push_cast; rfl
    · intro k _ kj
      rw [integral_mul_const, whole, if_neg (by rw [sub_eq_zero]; exact_mod_cast kj), zero_mul]
    · exact fun q => absurd hj q
  exact_mod_cast h

theorem fan_slope (M : ℕ) (x : ℕ → J) : ((∫ θ in (0 : ℝ)..(2 * Real.pi), (θ - Real.pi) * ‖fan M x θ‖ ^ 2 : ℝ) : ℂ) = 2 * Real.pi * skew M x := by
  rw [← integral_ofReal]
  have e : ∀ θ : ℝ, (((θ - Real.pi) * ‖fan M x θ‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ range M, ∑ k ∈ range M, ((θ - Real.pi : ℝ) : ℂ) * Complex.exp (((k - j : ℤ) : ℂ) * Complex.I * θ) * ⟪x j, x k⟫_ℂ := fun θ => by
    rw [Complex.ofReal_mul, fan_sq, mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_sum]; exact sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  simp only [e]
  rw [integral_finset_sum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  unfold skew
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, slope]
  by_cases h : j = k
  · subst h; simp
  · rw [if_neg h, if_neg (by rw [sub_eq_zero]; exact_mod_cast Ne.symm h)]
    push_cast; ring

/-- **Hilbert's inequality** for vectors. -/
theorem inequality (M : ℕ) (x : ℕ → J) : (skew M x).im = 0 ∧ |(skew M x).re| ≤ Real.pi * ∑ k ∈ range M, ‖x k‖ ^ 2 := by
  have pi := Real.pi_pos
  set I := ∫ θ in (0 : ℝ)..(2 * Real.pi), (θ - Real.pi) * ‖fan M x θ‖ ^ 2 with hI
  have e : skew M x = ((I / (2 * Real.pi) : ℝ) : ℂ) := by
    have := fan_slope M x
    rw [← hI] at this
    push_cast
    rw [this]
    field_simp
  rw [e]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have b : |I| ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.pi * ‖fan M x θ‖ ^ 2 := by
    have c := fan_cont M x
    refine (abs_integral_le_integral_abs (by positivity)).trans (integral_mono_on (by positivity) (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ h => ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖fan M x θ‖)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩) (sq_nonneg _)
  rw [integral_const_mul, fan_whole] at b
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity), div_le_iff₀ (by positivity)]
  linarith

#print axioms inequality
end Hilbert
