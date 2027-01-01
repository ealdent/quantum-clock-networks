import ClockFlow.RepeatSupport

/-! A unitary which commutes with a self-adjoint matrix on its range
commutes with it everywhere. Use equality of the trace squares. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

theorem trace_swap (u : U ∈ unitary (Operator I)) (A B : Operator I) :
    dot (channel U A) (channel U B)=dot A B := by
  unfold dot channel
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,before u,
    Matrix.mul_one,trace_mul_cycle,← Matrix.mul_assoc,before u,Matrix.one_mul]

omit [DecidableEq I] in
theorem gram_herm (r : R.IsHermitian) (U : Operator I) :
    (channel U R).IsHermitian := by
  simp only [IsHermitian,channel,conjTranspose_mul,conjTranspose_conjTranspose,
    r.eq,Matrix.mul_assoc]

theorem on_range (r : R.IsHermitian) (u : U ∈ unitary (Operator I))
    (h : U*R*R=R*U*R) : Commute U R := by
  have m : dot (channel Uᴴ R) R=dot R R := by
    unfold dot channel
    rw [conjTranspose_conjTranspose,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc R,← h,← Matrix.mul_assoc,← Matrix.mul_assoc,before u,Matrix.one_mul]
  have t : Uᴴ ∈ unitary (Operator I) := by
    change star U ∈ unitary (Operator I)
    rw [unitary.mem_iff,star_star]
    exact ⟨after u,before u⟩
  have s := Order.self_pair (gram_herm r Uᴴ) r
  rw [trace_swap t,m,dot_symm R (channel Uᴴ R),m,sub_self,weight_zero,sub_eq_zero] at s
  simpa only [conjTranspose_conjTranspose] using adjoint_commutes t ((fixed t).mp s)

theorem hidden.fixed_state (h : hidden H R Z) (z : Z ∈ unitary (Operator I))
    (w : R ∈ symmetries H) (r : R.IsHermitian) : Commute Z R :=
  on_range r z (h w)

end ClockFlow.Repeat
