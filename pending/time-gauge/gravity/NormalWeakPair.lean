import NormalPure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Two bounded probes recover a strictly positive quantity from weak derivatives -/
noncomputable section
namespace ADM.Quantum.NormalField.Weak
open TorusSpace Wheeler HJ Weight Shear MeasureTheory Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

def window (x : ℝ) := 1/(1+x^2)

def radial (t x : ℝ) := (Real.log (1+(t*x)^2) - Real.log (1+x^2))/2

def phase (t x : ℝ) := Real.arctan (t*x)

theorem window_pos (x : ℝ) : 0 < window x := by unfold window; positivity

theorem window_le (x : ℝ) : window x ≤ 1 := by
  rw [window,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

theorem window_mono {x y : ℝ} (h : |x| ≤ y) : window y ≤ window x := by
  exact one_div_le_one_div_of_le (by positivity)
    (by nlinarith [sq_abs x,pow_le_pow_left₀ (abs_nonneg x) h 2])

theorem radial_bound {t : ℝ} (ht : 1 ≤ t) (x : ℝ) : |radial t x| ≤ Real.log t := by
  have h : 0 < t := by linarith
  have h₂ : 1 ≤ t^2 := one_le_pow₀ ht
  have lo : 1+x^2 ≤ 1+(t*x)^2 := by
    rw [mul_pow]
    exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) h₂)
  have hi : 1+(t*x)^2 ≤ t^2*(1+x^2) := by rw [mul_pow]; linarith
  have a := Real.log_le_log (by positivity) lo
  have b := Real.log_le_log (by positivity) hi
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat] at b
  unfold radial
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem phase_bound (t x : ℝ) : |phase t x| ≤ Real.pi/2 :=
  abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩


theorem radial_deriv (t x : ℝ) :
    HasDerivAt (radial t) (t^2*x/(1+(t*x)^2)-x/(1+x^2)) x := by
  have a := ((((hasDerivAt_id' x).const_mul t).pow 2).const_add 1).log (by simp; positivity)
  have b := (((hasDerivAt_id' x).pow 2).const_add 1).log (by simp; positivity)
  convert (a.sub b).div_const 2 using 1
  norm_num
  ring

theorem phase_deriv (t x : ℝ) :
    HasDerivAt (phase t) (t * window (t*x)) x := by
  convert ((hasDerivAt_id' x).const_mul t).arctan using 1
  unfold window
  ring

theorem recover_window (t x : ℝ) :
    x * deriv (radial t) x = window x - window (t*x) := by
  rw [(radial_deriv t x).deriv,window,window]
  field_simp
  ring

#print axioms window_pos
#print axioms window_le
#print axioms window_mono
#print axioms radial_bound
#print axioms phase_bound
#print axioms radial_deriv
#print axioms phase_deriv
#print axioms recover_window
end ADM.Quantum.NormalField.Weak
