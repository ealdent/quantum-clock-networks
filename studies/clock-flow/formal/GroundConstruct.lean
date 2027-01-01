import ClockFlow.GroundRegion

/-! A positive two-by-two block realizing any feasible side
weights and real coherence. No square-root factorization is needed. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {X Y : Matrix J I ℂ}

def joint (X Y : Matrix J I ℂ) (b d t : ℝ) :=
  (b:ℂ) • side X + (d:ℂ) • side Y + (t:ℂ) • (X*Yᴴ+Y*Xᴴ)

omit [Fintype J] [DecidableEq I] in
theorem factor_joint (X Y : Matrix J I ℂ) (b u r : ℝ) :
    joint X Y b (r+b*u^2) (b*u) =
      (b:ℂ) • side (X+(u:ℂ) • Y) + (r:ℂ) • side Y := by
  unfold joint side
  rw [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_smul]
  push_cast
  module

omit [DecidableEq I] in
theorem side_positive (X : Matrix J I ℂ) {b : ℝ} (p : 0 ≤ b) :
    ((b:ℂ) • side X).PosSemidef :=
  (posSemidef_self_mul_conjTranspose X).smul (by simp [p] : (0:ℂ) ≤ b)

omit [DecidableEq I] in
theorem joint_positive (X Y : Matrix J I ℂ) {b d t : ℝ}
    (p : 0 ≤ b) (q : 0 ≤ d) (k : t^2 ≤ b*d) : (joint X Y b d t).PosSemidef := by
  by_cases n : b=0
  · have z : t=0 := by nlinarith
    simp only [joint,n,z,Complex.ofReal_zero,zero_smul,zero_add,add_zero]
    exact side_positive Y q
  let u := t / b
  have e : b*u=t := mul_div_cancel₀ t n
  have r : 0 ≤ d-b*u^2 := by
    apply nonneg_of_mul_nonneg_left _ (lt_of_le_of_ne p (Ne.symm n))
    rw [← e] at k
    nlinarith
  have v := factor_joint X Y b u (d-b*u^2)
  rw [sub_add_cancel,e] at v
  rw [v]
  exact (side_positive _ p).add (side_positive _ r)

theorem joint_trace (h : Images X Y) (b d t : ℝ) :
    trace (joint X Y b d t) = ((b+d:ℝ):ℂ) * size I := by
  unfold joint side size
  simp only [trace_add,trace_smul,smul_eq_mul]
  rw [trace_mul_comm X,trace_mul_comm Y,trace_mul_comm X Yᴴ,trace_mul_comm Y Xᴴ,
    h.left,h.right,h.away,h.other,trace_zero,trace_one]
  push_cast
  ring

end ClockFlow.GroundRelation
