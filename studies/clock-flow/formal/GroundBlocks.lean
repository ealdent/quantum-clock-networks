import ClockFlow.GroundConstruct

/-! Normalize on the data factor. The diagonal blocks contain
the two side probabilities. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
open scoped ComplexOrder
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
  {X Y : Matrix J I ℂ}

theorem read_left (h : Images X Y) (b d t : ℝ) :
    Xᴴ * joint X Y b d t = (b:ℂ) • Xᴴ + (t:ℂ) • Yᴴ := by
  simp only [joint,side,Matrix.mul_add,Matrix.mul_smul,← Matrix.mul_assoc,h.left,h.away,
    Matrix.one_mul,Matrix.zero_mul,smul_zero,add_zero]

omit [DecidableEq I] [Fintype J] in
theorem turn (X Y : Matrix J I ℂ) (b d t : ℝ) : joint X Y b d t = joint Y X d b t := by
  rw [joint,joint,add_comm ((b:ℂ) • _),add_comm (X*Yᴴ)]

variable [Nonempty I]

omit [DecidableEq I] in
theorem trace_factor {a : ℝ} {A : Obs I} (h : trace A = (a:ℂ) * size I) :
    trace (uniform I A) = a := by
  rw [uniform,trace_smul,h,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,size]
  have n : (Fintype.card I : ℂ) ≠ 0 := by positivity
  field_simp

theorem joint_weight (h : Images X Y) (b d t : ℝ) :
    trace (uniform I (joint X Y b d t)) = ((b+d:ℝ):ℂ) := by
  rw [uniform,trace_smul,joint_trace h,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,size]
  have n : (Fintype.card I : ℂ) ≠ 0 := by positivity
  field_simp

theorem read_pair (h : Images X Y) (b d t : ℝ) :
    avg (uniform I (joint X Y b d t)) (side X) = b ∧
    cross (uniform I (joint X Y b d t)) X Y = t := by
  rw [← cross_side,cross,cross]
  unfold uniform
  simp only [Matrix.mul_smul,Matrix.smul_mul,read_left h,Matrix.add_mul,h.left,h.away,h.other,
    h.right,smul_zero,add_zero,zero_add]
  have a (r : ℝ) : trace (uniform I ((r:ℂ) • (1 : Obs I))) = (r:ℂ) :=
    trace_factor (a:=r) (by rw [trace_smul,trace_one]; rfl)
  exact ⟨congrArg Complex.re (a b),congrArg Complex.re (a t)⟩

end ClockFlow.GroundRelation
