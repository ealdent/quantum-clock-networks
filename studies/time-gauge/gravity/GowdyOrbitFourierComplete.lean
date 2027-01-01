import Mathlib.Analysis.Fourier.AddCircle
import GowdyCauchyBessel
import GowdyUVBound

/-! # Completeness of the normalized real Gowdy coordinates

For continuous periodic data, the mean and both real coordinates at every
positive frequency suffice. We only sum the Fourier series of a difference
whose coefficients already vanish.
-/
noncomputable section
namespace ADM.Gowdy.OrbitFourier
open Real Cauchy UV
set_option maxHeartbeats 660000
variable {u v : ℝ → ℝ}

/-- The spatial average of a profile, separate from the positive frequencies. -/
def mean (u : ℝ → ℝ) : ℝ := (∫ x in 0..2*π, u x) / (2*π)

private theorem positive_modes (i : ℕ)
    (h : (coordinates u).1 i = 0 ∧ (coordinates u).2 i = 0) :
    (∫ x in 0..2*π, cos ((↑i+1) * x) * u x) = 0 ∧
    (∫ x in 0..2*π, sin ((↑i+1) * x) * u x) = 0 := by
  have ha : (√π)⁻¹ ≠ 0 := by positivity
  rw [cos_coordinate,sin_coordinate] at h
  simp only [mul_assoc,intervalIntegral.integral_const_mul,mul_eq_zero,ha,false_or] at h
  exact h

private theorem integer_modes (hm : mean u = 0)
    (h : ∀ i, (coordinates u).1 i = 0 ∧ (coordinates u).2 i = 0) (n : ℤ) :
    (∫ x in 0..2*π, cos ((n:ℝ) * x) * u x) = 0 ∧
    (∫ x in 0..2*π, sin ((n:ℝ) * x) * u x) = 0 := by
  cases n with
  | ofNat m =>
    cases m with
    | zero =>
      have he : (∫ x in 0..2*π, u x) = 0 :=
        (div_eq_zero_iff.mp hm).resolve_right two_pi_pos.ne'
      simp [he]
    | succ i => simpa using positive_modes i (h i)
  | negSucc i =>
    simpa only [Int.negSucc_eq,Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,
      neg_mul,cos_neg,sin_neg,intervalIntegral.integral_neg,neg_eq_zero] using
        positive_modes i (h i)

private theorem mode_eval (n : ℤ) (x : ℝ) :
    _root_.fourier n (x : AddCircle (2*π)) =
      (cos (n * x) : ℂ) + Complex.I * (sin (n * x) : ℂ) := by
  rw [fourier_coe_apply]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have he : 2 * (π : ℂ) * Complex.I * n * x / ↑(2 * π : ℝ) =
      ↑((n:ℝ) * x) * Complex.I := by
    push_cast
    field_simp
  rw [he,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin,mul_comm Complex.I]

private theorem circle_integral (hu : Continuous u) (hm : mean u = 0)
    (h : ∀ i, (coordinates u).1 i = 0 ∧ (coordinates u).2 i = 0) (n : ℤ) :
    (∫ x in 0..2*π, _root_.fourier n (x : AddCircle (2*π)) * (u x : ℂ)) = 0 := by
  have he (x : ℝ) : _root_.fourier n (x : AddCircle (2*π)) * (u x : ℂ) =
      ↑(cos (n * x) * u x) + Complex.I * ↑(sin (n * x) * u x) := by
    rw [mode_eval,add_mul,mul_assoc,Complex.ofReal_mul,Complex.ofReal_mul]
  have hc : Continuous (fun x : ℝ => (↑(cos (n * x) * u x) : ℂ)) := by fun_prop
  have hs : Continuous (fun x : ℝ => Complex.I * ↑(sin (n * x) * u x)) := by fun_prop
  simp_rw [he]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal,(integer_modes hm h n).1,(integer_modes hm h n).2]
  simp

theorem coordinates_zero (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (hm : mean u = 0)
    (h : ∀ i, (coordinates u).1 i = 0 ∧ (coordinates u).2 i = 0) : u = 0 := by
  letI : Fact (0 < 2*π) := ⟨two_pi_pos⟩
  have hp := pu.comp Complex.ofReal
  let F : C(AddCircle (2*π), ℂ) :=
    ⟨hp.lift,(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*π))).continuous_iff.mpr
      (Complex.continuous_ofReal.comp hu)⟩
  have he (x : ℝ) : F (x : AddCircle (2*π)) = (u x : ℂ) := hp.lift_coe x
  have hc (n : ℤ) : fourierCoeff F n = 0 := by
    rw [fourierCoeff_eq_intervalIntegral F n 0,zero_add]
    simp only [he,smul_eq_mul,circle_integral hu hm h,smul_zero]
  have hs : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F = (fun _ => 0) from funext hc]
    exact summable_zero
  funext x
  have hx := has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle (2*π))
  simp only [hc,zero_smul,he] at hx
  exact Complex.ofReal_eq_zero.mp (hx.unique hasSum_zero)

private theorem fourier_sub (hu : Continuous u) (hv : Continuous v)
    (θ : ℕ → ℝ) (i : ℕ) :
    Cauchy.fourier θ (u-v) i = Cauchy.fourier θ u i - Cauchy.fourier θ v i := by
  have ht : Continuous (test θ i) := by unfold test Back.harmonic; fun_prop
  simp only [Cauchy.fourier,Pi.sub_apply,mul_sub]
  exact intervalIntegral.integral_sub ((ht.mul hu).intervalIntegrable _ _)
    ((ht.mul hv).intervalIntegrable _ _)

/-- The mean completes the two real coefficient sequences on continuous
periodic profiles. -/
theorem determine (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (hv : Continuous v) (pv : Function.Periodic v (2*π))
    (hm : mean u = mean v)
    (h : ∀ i, (coordinates u).1 i = (coordinates v).1 i ∧
      (coordinates u).2 i = (coordinates v).2 i) : u = v := by
  apply sub_eq_zero.mp
  apply coordinates_zero (u := u-v) (hu.sub hv) (pu.sub pv)
  · simp only [mean,Pi.sub_apply]
    rw [intervalIntegral.integral_sub (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
      sub_div,sub_eq_zero]
    exact hm
  intro i
  simp only [coordinates,fourier_sub hu hv,sub_eq_zero]
  exact h i

#print axioms mean
#print axioms coordinates_zero
#print axioms determine

end ADM.Gowdy.OrbitFourier
