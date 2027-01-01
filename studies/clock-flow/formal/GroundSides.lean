import ClockFlow.GroundMean

/-! The two side projections, their sum and their difference. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X Y : Matrix J I ℂ}

def contrast (X Y : Matrix J I ℂ) := side X - side Y

omit [DecidableEq J] [Fintype I] in
theorem opposite (h : Images X Y) : Images Y X := ⟨h.right,h.left,h.other⟩

omit [DecidableEq J] in
theorem side_ok (u : Xᴴ*X=1) : legal (side X) := by
  refine ⟨by simp [IsHermitian,side],?_⟩
  rw [side,← Matrix.mul_assoc,Matrix.mul_assoc X Xᴴ X,u,Matrix.mul_one]

omit [DecidableEq J] in
theorem disjoint (h : Images X Y) : side X * side Y = 0 := by
  rw [side,side,← Matrix.mul_assoc,Matrix.mul_assoc X Xᴴ Y,h.away,Matrix.mul_zero,
    Matrix.zero_mul]

omit [DecidableEq J] in
theorem both_ok (h : Images X Y) : legal (side X + side Y) := by
  refine ⟨(side_ok h.left).1.add (side_ok h.right).1,?_⟩
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,disjoint h,disjoint (opposite h),
    (side_ok h.left).2,(side_ok h.right).2,add_zero,zero_add]

omit [DecidableEq J] in
theorem signed (h : Images X Y) :
    (contrast X Y)ᴴ = contrast X Y ∧ contrast X Y * contrast X Y = side X + side Y := by
  refine ⟨by rw [contrast,conjTranspose_sub,(side_ok h.left).1.eq,(side_ok h.right).1.eq],?_⟩
  rw [contrast,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,disjoint h,disjoint (opposite h),
    (side_ok h.left).2,(side_ok h.right).2,sub_zero,zero_sub,sub_neg_eq_add]

theorem exchange (h : Images X Y) : flipSide (plane X Y) * side X = side Y * flipSide (plane X Y) := by
  have k : flipSide (plane X Y) * Y = X := by
    rw [unordered]
    exact recover (opposite h)
  have e : Yᴴ * flipSide (plane X Y) = Xᴴ := by
    simpa only [conjTranspose_mul,self_flip (plane_herm _ _)] using congrArg Matrix.conjTranspose k
  rw [side,side,← Matrix.mul_assoc,← partner,recover h,Matrix.mul_assoc Y Yᴴ,e]

theorem anti (h : Images X Y) :
    flipSide (plane X Y) * contrast X Y = -(contrast X Y * flipSide (plane X Y)) := by
  have b := exchange (opposite h)
  rw [unordered] at b
  rw [contrast,Matrix.mul_sub,exchange h,b,Matrix.sub_mul,neg_sub]

end ClockFlow.GroundRelation
