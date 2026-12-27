import ClockFlow.RepeatSpectrum

/-! The relevant test is linear even when the initial density has a kernel.
No inverse or pure reference is assumed. -/
noncomputable section
namespace ClockFlow.Repeat
open Matrix Finset Conserving Tag Answer
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I D : Type*} [Fintype I] [DecidableEq I] {H : D → Operator I}
  {U V X Y R Z A B P Q : Operator I}

def agrees (Z R : Operator I) : Submodule ℂ (Operator I) where
  carrier := {B | Z*B*R=B*Z*R}
  zero_mem' := by simp
  add_mem' := by
    intro A B a b
    change Z*(A+B)*R=(A+B)*Z*R
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,Matrix.add_mul,
      show Z*A*R=A*Z*R from a,show Z*B*R=B*Z*R from b]
  smul_mem' := by
    intro c B b
    change Z*(c • B)*R=(c • B)*Z*R
    simp only [Matrix.mul_smul,Matrix.smul_mul,show Z*B*R=B*Z*R from b]

omit [DecidableEq I] in
theorem test_iff : P ∈ agrees Z R ↔ Z*P*R=P*Z*R := Iff.rfl

def hidden (H : D → Operator I) (R Z : Operator I) := symmetries H ≤ agrees Z R

theorem hidden_iff :
    hidden H R Z ↔ ∀ P ∈ symmetries H, IsStarProjection P → Z*P*R=P*Z*R :=
  ⟨fun h _ p _ => h p,fun h => sharp_span h⟩

theorem here_mul (a : A ∈ symmetries H) (b : B ∈ symmetries H) : A*B ∈ symmetries H :=
  fun Q q => (central_iff.mp a Q q).mul_left (central_iff.mp b Q q)

theorem here_adj (a : A ∈ symmetries H) : Aᴴ ∈ symmetries H :=
  (with_adj H).central A a

theorem here_one (H : D → Operator I) : (1:Operator I) ∈ symmetries H :=
  (allowed_iff.mp (idle H)).2

theorem whole (r : IsUnit R) :
    hidden H R Z ↔ ∀ B ∈ symmetries H, Commute Z B :=
  ⟨fun h _ b => r.mul_right_cancel (test_iff.mp (h b)),fun h B b =>
    test_iff.mpr (congrArg (· * R) (h B b).eq)⟩

theorem full_implies (h : ∀ B ∈ symmetries H, Commute Z B) (R : Operator I) :
    hidden H R Z :=
  fun B b => test_iff.mpr (congrArg (· * R) (h B b).eq)

end ClockFlow.Repeat
