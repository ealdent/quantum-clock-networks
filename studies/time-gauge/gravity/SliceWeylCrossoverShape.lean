import SliceWeylCrossoverBorn

/-! # Exact finite-interval Fourier response of the rank-one return test -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Crossover
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open Branch.Coherent (select select_apply select_projection)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

def shape (a : ℝ) : ℂ := ∫ s in (0:ℝ)..1, phase (a*s)

theorem shape_zero : shape 0 = 1 := by
  simp [shape,intervalIntegral.integral_const]

theorem shape_exp {a : ℝ} (ha : a ≠ 0) :
    shape a = (phase a - 1) * (1/((a:ℂ)*Complex.I)) := by
  simpa only [shape,mul_one] using Line.oscillation ha 1 1

theorem shape_sinc (a : ℝ) : shape a = phase (a/2) * (Real.sinc (a/2):ℂ) := by
  by_cases ha : a = 0
  · subst a; simp [shape_zero]
  have h : phase (a/2) - phase (-(a/2)) =
      2 * (Real.sin (a/2):ℂ) * Complex.I := by
    rw [phase_neg,Complex.sub_conj,phase,Complex.exp_ofReal_mul_I_im]
    push_cast
    rfl
  have he : phase a - 1 = phase (a/2) * (2 * (Real.sin (a/2):ℂ) * Complex.I) := by
    rw [← h,mul_sub,← phase_add,← phase_add,add_halves,add_neg_cancel,Particles.phase_zero]
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha
  rw [shape_exp ha,he,Real.sinc_of_ne_zero (by exact div_ne_zero ha (by norm_num)),
    Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_ofNat]
  field_simp

theorem shape_continuous : Continuous shape := by
  rw [show shape = (fun a => phase (a/2) * (Real.sinc (a/2):ℂ)) from funext shape_sinc]
  unfold phase
  fun_prop

theorem shape_bound {a : ℝ} (ha : a ≠ 0) : ‖shape a‖ ≤ 2/|a| := by
  rw [shape_exp ha,norm_mul,norm_div,norm_one,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right
    (by simpa only [phase_norm,norm_one,one_add_one_eq_two] using norm_sub_le (phase a) 1)
    (abs_nonneg _)

theorem average_eq (a : ℝ) {T : ℝ} (hT : T ≠ 0) :
    (T:ℂ)⁻¹ * (∫ t in (0:ℝ)..T, phase (a*t)) = shape (a*T) := by
  have he := intervalIntegral.integral_comp_mul_left (a:=0) (b:=1) (fun t => phase (a*t)) hT
  simp only [mul_zero,mul_one,Complex.real_smul,Complex.ofReal_inv] at he
  rw [← he,shape]
  simp only [mul_assoc]

def line (R : ℕ) (T : ℝ) : ℂ := Line.coefficient 1 (detector R) (state R) (state R) T

theorem line_exact {R : ℕ} (hR : 1 < R) {T : ℝ} (hT : T ≠ 0) :
    line R T = shape T / 2 + shape ((2+δ R)*T) / 4 + shape (-(δ R)*T) / 4 := by
  have hi (a z : ℝ) : IntervalIntegrable (fun t => phase (a*t)/(z:ℂ)) volume 0 T := by
    have h : Continuous (fun t : ℝ => phase (a*t)/(z:ℂ)) := by unfold phase; fun_prop
    exact h.intervalIntegrable _ _
  have h : (fun t => phase (1*t) * reading R t) = fun t =>
      phase (1*t)/2 + phase ((2+δ R)*t)/4 + phase (-(δ R)*t)/4 := by
    funext t
    rw [one_mul,probe_expansion hR]
  change (T:ℂ)⁻¹ * (∫ t in (0:ℝ)..T, phase (1*t) * reading R t) = _
  have h1 := hi 1 2
  have h2 := hi (2+δ R) 4
  have h3 := hi (-(δ R)) 4
  simp only [Complex.ofReal_ofNat] at h1 h2 h3
  rw [h,intervalIntegral.integral_add (h1.add h2) h3,intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_div,intervalIntegral.integral_div,intervalIntegral.integral_div,
    mul_add,mul_add,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,average_eq _ hT,
    average_eq _ hT,average_eq _ hT,one_mul]

#print axioms shape_sinc
#print axioms shape_bound
#print axioms line_exact
end ADM.Slice.Tidal.Fock.Crossover
