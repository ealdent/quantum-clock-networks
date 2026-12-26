import ClockFlow.GroundOverlap

/-! The three probabilities of the blank, output and ground
tests obey a sharp ellipse even for mixed states. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ} {W : Obs J}

def region (b d g : ℝ) := 0 ≤ b ∧ 0 ≤ d ∧ b+d ≤ 1 ∧ (2*g-b-d)^2 ≤ 4*b*d

omit [DecidableEq I] [DecidableEq J] in
theorem ground_mass (h : W.PosSemidef) (X Y : Matrix J I ℂ) :
    2 * avg W (plane X Y) = avg W (side X) + avg W (side Y) + 2 * cross W X Y := by
  have u : plane X Y = (((1/2:ℝ):ℂ)) • side (X+Y) := by simp [plane,side]
  rw [u,avg_scale,← cross_side,← cross_side,← cross_side]
  have k := cross_swap h X Y
  unfold cross at *
  rw [conjTranspose_add,Matrix.add_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    trace_add,trace_add,trace_add,Complex.add_re,Complex.add_re,Complex.add_re]
  linarith

theorem necessary (h : Images X Y) (d : density W) :
    region (avg W (side X)) (avg W (side Y)) (avg W (plane X Y)) := by
  refine ⟨cross_pos d.1 X,cross_pos d.1 Y,?_,?_⟩
  · rw [← avg_add]
    exact avg_le d (both_ok h)
  rw [ground_mass d.1]
  nlinarith only [ellipse d.1 X Y]

theorem region.disk {b d g : ℝ} (h : region b d g) : (b-d)^2 ≤ 4*g*(b+d-g) := by
  nlinarith only [h.2.2.2]

theorem region.ground {b d g : ℝ} (h : region b d g) : 0 ≤ g ∧ g ≤ b+d := by
  have v : 0 ≤ g*(b+d-g) := by nlinarith only [h.disk,sq_nonneg (b-d)]
  have a := add_nonneg h.1 h.2.1
  constructor
  · by_contra! p
    exact (not_lt.mpr v) (mul_neg_of_neg_of_pos p (by linarith))
  by_contra! p
  exact (not_lt.mpr v) (mul_neg_of_pos_of_neg (by linarith) (by linarith))

theorem region.blank {b d g : ℝ} (h : region b d g) :
    b ≤ 1/2 + Real.sqrt (g*(1-g)) := by
  have p := h.ground.1
  have q := h.ground.2.trans h.2.2.1
  have t := Real.sq_sqrt (mul_nonneg p (sub_nonneg.mpr q))
  have r : b-d ≤ 2 * Real.sqrt (g*(1-g)) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [h.disk,mul_le_mul_of_nonneg_left h.2.2.1 p,t]
  linarith only [r,h.2.2.1]

end ClockFlow.GroundRelation
