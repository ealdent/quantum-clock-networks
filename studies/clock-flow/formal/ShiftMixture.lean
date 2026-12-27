import ClockFlow.ShiftTwo

/-! A stationary mixture of the two occupied labels. Each insertion
and the first unread measurement separately preserve this input. -/
noncomputable section
namespace ClockFlow.Shifts
open Matrix Finset Conserving Repeat
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator ComplexConjugate

def upper := ray (true,true)
def mixture := (1/2:ℝ) • (input+upper)

theorem upper_constraint : H ()*upper=0 := by
  rw [H,charges,upper,ray,diag_single]
  simp [total,dual]

theorem mix_density : GroundRelation.density mixture := by
  have x : GroundRelation.density input := ray_density _
  have y : GroundRelation.density upper := ray_density _
  refine ⟨nonneg_iff_posSemidef.mp <|
    smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (add_nonneg x.1.nonneg y.1.nonneg),?_⟩
  rw [mixture,trace_smul,trace_add,x.2,y.2,Complex.real_smul]
  norm_num

theorem mix_constraint : H ()*mixture=0 := by
  rw [mixture,Matrix.mul_smul,Matrix.mul_add,constrained,upper_constraint,add_zero,smul_zero]

theorem mix_here : mixture ∈ symmetries H := by
  have k : input ∈ symmetries H := ray_here _ _
  have m : upper ∈ symmetries H := ray_here _ _
  exact fun B b => ((central_iff.mp k _ b).add_left (central_iff.mp m _ b)).smul_left (1/2:ℝ)

theorem mix_steady : channel first mixture=mixture := by
  have q : channel first upper=upper :=
    ray_kept _ (u:=left level Real.pi) (fun _ => phase_length _ _)
  apply (fixed first_allowed.1).mpr
  exact (((fixed first_allowed.1).mp untouched_input).add_right
    ((fixed first_allowed.1).mp q)).smul_right (1/2:ℝ)

theorem mix_attribution : normalizedAny H mixture first second :=
  zero_mirror mix_density.1.nonneg mix_here mix_constraint _

end ClockFlow.Shifts
