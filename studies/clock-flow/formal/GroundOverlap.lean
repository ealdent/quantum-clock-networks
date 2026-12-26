import ClockFlow.GroundSides

/-! A covariance inequality for the two sides of any state.
The normalization is immaterial. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J]
  {W : Obs J}

def cross (W : Obs J) (X Y : Matrix J I ℂ) : ℝ := (trace (Xᴴ * W * Y)).re

theorem cross_swap (h : W.PosSemidef) (X Y : Matrix J I ℂ) :
    cross W X Y = cross W Y X := by
  have e : star (trace (Xᴴ * W * Y)) = trace (Yᴴ * W * X) := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,h.1.eq,
      conjTranspose_conjTranspose,Matrix.mul_assoc]
  unfold cross
  rw [← e]
  simp

theorem cross_side (W : Obs J) (X : Matrix J I ℂ) : cross W X X = avg W (side X) := by
  rw [avg,cross,side,trace_mul_cycle Xᴴ W X]

theorem cross_bound (h : W.PosSemidef) (X Y : Matrix J I ℂ) (r : ℝ) :
    0 ≤ r^2 * avg W (side X) + 2*r*cross W X Y + avg W (side Y) := by
  have a := (Complex.nonneg_iff.mp
    (h.conjTranspose_mul_mul_same ((r:ℂ) • X + Y)).trace_nonneg).1
  simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_smul,
    smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero] at a
  rw [← cross_side,← cross_side]
  have e := cross_swap h X Y
  unfold cross at *
  nlinarith only [a,congrArg (r * ·) e]

theorem cross_pos (h : W.PosSemidef) (X : Matrix J I ℂ) : 0 ≤ avg W (side X) := by
  rw [← cross_side]
  exact (Complex.nonneg_iff.mp (h.conjTranspose_mul_mul_same X).trace_nonneg).1

theorem quadratic (b d t : ℝ) (p : 0 ≤ b) (q : 0 ≤ d)
    (h : ∀ r : ℝ, 0 ≤ r^2*b + 2*r*t + d) : t^2 ≤ b*d := by
  by_cases z : b = 0
  · subst b
    by_cases a : t = 0
    · simp [a]
    have k := h (-(d+1)/t)
    rw [mul_assoc 2,div_mul_cancel₀ _ a] at k
    linarith
  have k := h (-t/b)
  have eq : b * ((-t/b)^2*b + 2*(-t/b)*t + d) = b*d - t^2 := by
    field_simp
    ring
  exact sub_nonneg.mp (eq ▸ mul_nonneg p k)

theorem ellipse (h : W.PosSemidef) (X Y : Matrix J I ℂ) :
    (cross W X Y)^2 ≤ avg W (side X) * avg W (side Y) :=
  quadratic _ _ _ (cross_pos h X) (cross_pos h Y) (cross_bound h X Y)

end ClockFlow.GroundRelation
