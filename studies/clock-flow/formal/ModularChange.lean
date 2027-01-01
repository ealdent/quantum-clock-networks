import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A positive drift pays for motion under a modular unitary.
The signed generator may be unbounded in both directions. -/
noncomputable section
namespace ClockFlow.Broadcast
open Real MeasureTheory
variable {a b c x y z s t m : ℝ}

def excess (x : ℝ) := exp (-x)-1+x

theorem forward (h : 0 ≤ x) : x^2 ≤ excess x*(2+x) := by
  let f := fun x => x-2+(x+2)*exp (-x)
  have j (u : ℝ) : HasDerivAt f ((exp u-(1+u))*exp (-u)) u := by
    unfold f
    convert ((hasDerivAt_id' u).sub_const 2).add
      (((hasDerivAt_id' u).add_const 2).mul (hasDerivAt_id' u).neg.exp) using 1
    simp only [Pi.neg_apply]
    have g : exp u*exp (-u)=1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    linarith
  have q : Monotone f := monotone_of_hasDerivAt_nonneg j (fun u =>
    mul_nonneg (by linarith [add_one_le_exp u]) (exp_pos _).le)
  have t := q h
  simp only [f,neg_zero,exp_zero] at t
  unfold excess
  linarith

theorem reverse (h : 0 ≤ x) : excess x ≤ excess (-x) := by
  let f := fun x => exp x-exp (-x)-2*x
  have j (u : ℝ) : HasDerivAt f (exp u+exp (-u)-2) u := by
    unfold f
    convert ((hasDerivAt_exp u).sub (hasDerivAt_id' u).neg.exp).sub
      ((hasDerivAt_id' u).const_mul 2) using 1
    simp only [Pi.neg_apply]
    ring
  have q : Monotone f := monotone_of_hasDerivAt_nonneg j (fun u => by
    change 0 ≤ exp u+exp (-u)-2
    linarith [add_one_le_exp u,add_one_le_exp (-u)])
  have t := q h
  simp only [f,neg_zero,exp_zero] at t
  unfold excess
  rw [neg_neg]
  linarith

theorem bill (x : ℝ) : x^2 ≤ excess x*(2+|x|) := by
  rcases le_total 0 x with h|h
  · simpa [abs_of_nonneg h] using forward h
  have f := neg_nonneg.mpr h
  have j := (forward f).trans (mul_le_mul_of_nonneg_right (reverse f) (by linarith))
  simpa [abs_of_nonpos h] using j

theorem phase (x : ℝ) : 2*(1-cos x) ≤ x^2 ∧ 1-cos x ≤ |x| := by
  have q := sin_sq_eq_half_sub (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at q
  have m := abs_sin_le_abs (x := x/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at m
  have n := abs_sin_le_one (x/2)
  have y := mul_le_mul n m (abs_nonneg _) zero_le_one
  rw [← sq,sq_abs] at y
  constructor
  · nlinarith [sin_sq_le_sq (x := x/2)]
  linarith

theorem rapid (s x : ℝ) :
    1-cos (s*x) ≤ (|s|+s^2)*excess x := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2+|x|)
  have a := mul_le_mul_of_nonneg_left (bill x) (by positivity : 0 ≤ |s|+s^2)
  obtain ⟨k,j⟩ := phase (s*x)
  rw [abs_mul] at j
  have t := mul_le_mul_of_nonneg_right j (abs_nonneg x)
  rw [mul_assoc,← sq,sq_abs] at t
  linarith

end ClockFlow.Broadcast
