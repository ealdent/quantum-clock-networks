import ClockFlow.PredictLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The majority guarantee also has a strict endpoint.
An entire connected family of qubit settings admits weak majority
labels, with opposite predictions for its identity and swap settings. -/
noncomputable section
namespace ClockFlow.SharpPrediction
open Real Finset

theorem rotate_linear (a b : ℝ) (z : ℂ) (v w : Bit) :
    rot a b (z • v+w) = z • rot a b v+rot a b w := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rot,Complex.real_smul] <;> ring

theorem same_bit (i : Bool) (v : Bit) (k : axes.zone i v) (a b : ℝ) :
    born meter i (rot a b v)=a^2 := by
  have t := split_sq v
  rw [k.1] at t
  have h := k.2
  cases i <;> simp at h <;> simp [h] at t <;>
    simp [measured,rot,h,Real.norm_eq_abs,mul_pow,sq_abs,← t]

def angle (t : ℝ) := rot (cos t) (sin t)

def vote (t : ℝ) (i : Bool) := if 1/2 ≤ cos t^2 then i else !i

theorem angle_product (t u : ℝ) (v : Bit) :
    angle (t+u) v = angle t (angle u v) := by
  rw [angle,angle,angle,cos_add,sin_add,rot_product]

theorem angle_inner (t : ℝ) (v w : Bit) :
    inner ℝ (angle t v) (angle t w) = inner ℝ v w :=
  rot_inner _ _ (cos_sq_add_sin_sq _) _ _

theorem vote_ok (t : ℝ) (i : Bool) (v : Bit) (k : axes.zone i v) :
    1/2 ≤ born meter (vote t i) (angle t v) := by
  rw [angle,vote]
  split
  · rw [same_bit i v k]
    assumption
  rw [alternate i v k]
  linarith [cos_sq_add_sin_sq t]

theorem vote_moves (i : Bool) : vote 0 i=i ∧ vote (π/2) i=(!i) := by
  norm_num [vote]

theorem tie (i : Bool) (v : Bit) (k : axes.zone i v) :
    born meter i (angle (π/4) v) = 1/2 ∧ born meter (!i) (angle (π/4) v) = 1/2 := by
  rw [angle,same_bit i v k,alternate i v k,cos_pi_div_four,sin_pi_div_four,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

end ClockFlow.SharpPrediction
