import Frontiers.path_capacity.extensions.Uhlmann

/-! The Bures angle is the minimum spherical distance between
purifications. Flatten the columns into Euclidean space, using its
underlying real inner product. -/
namespace PathMoments
open Matrix SignalInfo SignalRead Real
open scoped MatrixOrder ComplexOrder RealInnerProductSpace
noncomputable section
variable {E : Type} [Fintype E] [DecidableEq E]

abbrev Amp (F : Type) := EuclideanSpace ℂ (F × F)
def ket (A : CMat E) : Amp E := WithLp.toLp 2 fun p => A p.2 p.1
def arr (x : Amp E) : CMat E := Matrix.of fun i j => x (j,i)
def out (x : Amp E) := arr x * (arr x)ᴴ
def turn (A B : CMat E) := arccos (root A B)

omit [DecidableEq E] [Fintype E] in
theorem entry (A : CMat E) : arr (ket A) = A := rfl

omit [DecidableEq E] in
theorem lift_trace (A B : CMat E) : ⟪ket A,ket B⟫ = (Aᴴ * B).trace.re := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp [ket,trace,Matrix.mul_apply,real_inner_eq_re_inner ℂ,RCLike.inner_apply,mul_comm]

omit [DecidableEq E] in
theorem ket_unit (X : CMat E) (h : (X * Xᴴ).trace = 1) : ‖ket X‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq,lift_trace,trace_mul_comm,h,Complex.one_re,one_pow]

omit [DecidableEq E] in
theorem out_pos (x : Amp E) : (out x).PosSemidef :=
  posSemidef_mul_conjTranspose_self' _

omit [DecidableEq E] in
theorem out_trace {x : Amp E} (h : ‖x‖ = 1) : (out x).trace = 1 := by
  have a := lift_trace (arr x) (arr x)
  rw [trace_mul_comm,real_inner_self_eq_norm_sq,show ket (arr x) = x from rfl,h,one_pow] at a
  exact Complex.ext a.symm (Complex.nonneg_iff.mp (out_pos x).trace_nonneg).2.symm

omit [DecidableEq E] in
theorem out_cont : Continuous (out (E:=E)) := by
  have e : Continuous (arr (E:=E)) := continuous_matrix fun i j =>
    PiLp.continuous_apply _ _ _
  exact e.matrix_mul e.matrix_conjTranspose

variable [Nonempty E]

theorem projected_angle {x y : Amp E} (h : ‖x‖ = 1) (k : ‖y‖ = 1) :
    turn (out x) (out y) ≤ InnerProductGeometry.angle x y := by
  rw [turn,InnerProductGeometry.angle,h,k,mul_one,div_one]
  apply antitone_arccos
  exact (lift_trace (arr x) (arr y)).trans_le (overlap_le _ _)

omit [Nonempty E] in
theorem realize_angle {A B : CMat E} (a : A.PosSemidef) (b : B.PosSemidef)
    (t : A.trace = 1) (u : B.trace = 1) :
    ∃ y : Amp E, ‖y‖ = 1 ∧ out y = B ∧
      InnerProductGeometry.angle (ket (CFC.sqrt A)) y = turn A B := by
  obtain ⟨Y,k,m⟩ := aligned (A:=A) b
  have h := ket_unit Y (by rw [k,u])
  refine ⟨ket Y,h,k,?_⟩
  rw [InnerProductGeometry.angle,ket_unit (CFC.sqrt A) (by rw [square a,t]),h,mul_one,div_one,
    lift_trace,m,turn]

theorem turn_triangle {A B C : CMat E} (a : A.PosSemidef) (b : B.PosSemidef)
    (c : C.PosSemidef) (s : A.trace = 1) (t : B.trace = 1) (u : C.trace = 1) :
    turn A C ≤ turn A B + turn B C := by
  obtain ⟨x,h,r,f⟩ := realize_angle b a t s
  obtain ⟨y,k,q,g⟩ := realize_angle b c t u
  have e := (projected_angle h k).trans (PathSphere.angle_triangle x (ket (CFC.sqrt B)) y)
  rw [r,q,InnerProductGeometry.angle_comm x,f,g,show turn B A = turn A B by rw [turn,turn,root_symm]] at e
  exact e

end
end PathMoments
