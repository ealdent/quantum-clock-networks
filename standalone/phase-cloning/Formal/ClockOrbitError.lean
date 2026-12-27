import Formal.ClockOrientation

/-!
Quantitative obstruction to fitting the mixed readings, allowing
error at both endpoints and arbitrary elapsed times. The two selected
matrix elements suffice to see the discrepancy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

def mismatchMode (p : ℝ) (D : Twin (Basis n q)) :=
  (1-(p:ℂ))*component false D - p*component true D

def miss (D E : Twin (Basis n q)) := max ‖component false D - component false E‖
    ‖component true D - component true E‖

variable (p : ℝ) (e : (n:ZMod q) ≠ 0)

theorem observable (hp : 0 ≤ p) (h : p ≤ 1) (D E : Twin (Basis n q)) :
    ‖mismatchMode p D - mismatchMode p E‖ ≤ miss D E := by
  have k : mismatchMode p D - mismatchMode p E =
      (↑(1-p):ℂ)*(component false D-component false E) -
      p*(component true D-component true E) := by
    rw [Complex.ofReal_sub,Complex.ofReal_one]; unfold mismatchMode; ring
  rw [k]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg hp]
  have u : ‖component false D-component false E‖ ≤ miss D E := le_max_left _ _
  have v : ‖component true D-component true E‖ ≤ miss D E := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h),mul_le_mul_of_nonneg_left v hp]

include e
theorem mixed_size (t : ZMod n) :
    ‖mismatchMode p (blended p q t)‖ = |p*(1-p)*amplitude n*(phase false t).im| := by
  have k : mismatchMode p (blended p q t) =
      ↑(p*(1-p)*amplitude n*(phase false t).im) * Complex.I := by
    rw [mismatchMode,mixed_element p false _ e,mixed_element p true _ e,
      fraction,fraction,if_neg (by decide),if_pos rfl,relative,relative,← Bool.not_false,
      phase_conj,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
    have w : phase false t - conj (phase false t) = 2*↑(phase false t).im*Complex.I := by
      apply Complex.ext <;> simp
      ring
    linear_combination ((p:ℂ)*(1-p)*↑(amplitude n)/2)*w
  rw [k,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem invariant (D : ℝ → Twin (Basis n q)) (d : Solves D) (s : ℝ) :
    ‖mismatchMode p (D s)‖ = ‖mismatchMode p (D 0)‖ := by
  have h : mismatchMode p (D s) = rotation (spacing n) s * mismatchMode p (D 0) := by
    unfold mismatchMode component
    rw [evolution_test false e D d,evolution_test true e D d]
    ring
  rw [h,norm_mul,rotation,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem orbit_error (hp : 0 ≤ p) (h : p ≤ 1) (D : ℝ → Twin (Basis n q)) (d : Solves D)
    (s : ℝ) (t : ZMod n) :
    |p*(1-p)*amplitude n*(phase false t).im| ≤
      miss (blended p q 0) (D 0) + miss (blended p q t) (D s) := by
  have u := observable p hp h (blended p q 0) (D 0)
  have v := observable p hp h (blended p q t) (D s)
  have z : mismatchMode p (blended (n:=n) p q 0) = 0 := by
    rw [← norm_eq_zero,mixed_size p e,phase_zero,Complex.one_im,mul_zero,abs_zero]
  rw [z,zero_sub,norm_neg,← invariant p e D d s] at u
  rw [← mixed_size p e]
  linarith [norm_le_norm_sub_add (mismatchMode p (blended p q t)) (mismatchMode p (D s))]

end ClockNetwork.Resonance
