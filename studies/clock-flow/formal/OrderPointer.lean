import ClockFlow.OrderCharge

/-! A ready pointer, a reversible interaction and a resolved record.
A single identity on indicated inputs determines every output amplitude. -/
noncomputable section
namespace ClockFlow.Order
open Matrix Finset Conserving Tag
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L J D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {P F A B X Y H U : Operator I} {G : Operator J}
  {M N : Matrix J I ℂ} {K T : L → Operator I}
variable {E : D → Operator I} {C : D → L → Operator I} {p : L}
  {V : Operator (I × L)}

def ready (p : L) (X : Operator I) (l : L) := if l=p then X else 0

def branches (p : L) (V : Operator (I × L)) := takeRow (V*stack (ready p 1))

omit [DecidableEq I] in
theorem ready_gram (p : L) (X : Operator I) : gram (ready p X)=Xᴴ*X := by
  rw [gram,sum_eq_single p]
  · simp [ready]
  · intro l _ h
    simp [ready,h]
  simp

theorem act (p : L) (V : Operator (I × L)) (X : Operator I) :
    V*stack (ready p X)=stack fun l => branches p V l*X := by
  have g : stack (ready p X)=stack (ready p (1:Operator I))*X := by
    rw [stack_product]
    exact congrArg stack (funext fun l => by by_cases d : l=p <;> simp [ready,d])
  rw [g,← Matrix.mul_assoc,← stack_product,branches,stack_take]

theorem preserves_gram (v : V ∈ unitary (Operator (I × L))) (m : V*stack K=stack T) :
    gram T=gram K := by
  rw [← stack_gram,← m,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,
    before v,Matrix.mul_one,stack_gram]

theorem built_complete (p : L) (v : V ∈ unitary (Operator (I × L))) :
    complete (branches p V) := by
  have q := preserves_gram (K:=ready p 1) (T:=branches p V) v rfl
  rwa [ready_gram,conjTranspose_one,Matrix.one_mul] at q

omit [Fintype L] [DecidableEq I] in
theorem ready_preserves (z : ∀ i, C i p=E i) (a : ∀ i, Commute X (E i)) :
    preserves E C (ready p X) := by
  intro i l
  by_cases n : l=p
  · subst l
    simp only [ready,z]
    exact (a i).symm.eq
  simp [ready,n]

theorem built_preserves (z : ∀ i, C i p=E i) (v : legal C V) :
    preserves E C (branches p V) := by
  intro i
  rw [← stack_charge,branches,stack_take,← Matrix.mul_assoc,(v.2 i).symm.eq,Matrix.mul_assoc,
    (stack_charge i).mpr (ready_preserves z (fun _ => Commute.one_left _) i),Matrix.mul_assoc]

end ClockFlow.Order
