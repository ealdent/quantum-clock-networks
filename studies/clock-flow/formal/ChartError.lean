import ClockFlow.PinEstimate

/-! Back to the real chart. The first three circular harmonics give
a quadratic change of the real coordinate. The remainder is explicit. -/
noncomputable section
namespace ClockFlow.Calibration
open Golden MeasureTheory
variable {D ε W x y u v a b r : ℝ}

def chord2 (y u : ℝ) := 4*(y-u)^2/((1+y^2)*(1+u^2))
def swing (y u : ℝ) := 2*(y-u)*(1+y*u)/((1+y^2)*(1+u^2))
def realPart (u : ℝ) := (u^2-1)/(1+u^2)
def imagPart (u : ℝ) := -2*u/(1+u^2)
def curve (A B C u : ℝ) := (A*(1+u^2)+B*(u^2-1)-2*C*u)/2
def restOnLine (T : ℝ → ℝ) (b A B C y : ℝ) :=
  swing (T y) (y+b)-low A B C (realPart (y+b)) (imagPart (y+b))

theorem chart_identity (u y A B C : ℝ) :
    y-u-curve A B C u =
    ((1+u^2)/2)*(swing y u-low A B C (realPart u) (imagPart u)) +
      y*(1+u^2)/4*chord2 y u := by
  unfold curve low realPart imagPart swing chord2
  field_simp
  ring

theorem chart_norm (y u : ℝ) :
    (realPart y-realPart u)^2+(imagPart y-imagPart u)^2 = chord2 y u := by
  unfold realPart imagPart chord2
  field_simp
  ring

theorem chart_sine (y u : ℝ) :
    realPart u*imagPart y-imagPart u*realPart y = swing y u := by
  unfold realPart imagPart swing
  field_simp
  ring

theorem displacement (p : 0 ≤ D) (h : D ≤ 1/1000000) (v : |u| ≤ 8)
    (e : chord2 y u ≤ D^2) :
    |y| ≤ 9 ∧ |y-u| ≤ 50*D := by
  rw [chord2,div_le_iff₀ (by positivity)] at e
  have w : 1+u^2 ≤ 65 := by linarith [sq_abs u,pow_le_pow_left₀ (abs_nonneg _) v 2]
  have b := e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 1+y^2)) (sq_nonneg _))
  have d : |y| ≤ 9 := by
    have l := b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h 2)
      (by positivity : 0 ≤ (1+y^2)*65))
    by_contra! f
    have q : 9 ≤ 9*|y-u| := by linarith [abs_sub_abs_le_abs_sub y u]
    have j : |y| ≤ 9*|y-u| := by linarith [abs_sub_abs_le_abs_sub y u]
    nlinarith only [l,pow_le_pow_left₀ (abs_nonneg _) j 2,sq_abs y,sq_abs (y-u),
      pow_le_pow_left₀ (show (0:ℝ) ≤ 9 by norm_num) q 2]
  refine ⟨d,?_⟩
  have j := pow_le_pow_left₀ (abs_nonneg _) d 2
  rw [sq_abs] at j
  have l := b.trans (mul_le_mul_of_nonneg_left
    (by linarith : (1+y^2)*65 ≤ 82*65) (sq_nonneg _))
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg D]

theorem no_fold (y u : ℝ) (p : chord2 y u ≤ 1) :
    chord2 y u ≤ 4*(swing y u)^2 := by
  have k : (swing y u)^2 = chord2 y u-(chord2 y u)^2/4 := by
    unfold swing chord2
    field_simp
    ring
  have d : 0 ≤ chord2 y u := by unfold chord2; positivity
  nlinarith

end ClockFlow.Calibration
