import ClockFlow.PairedDecision

/-! Both signed exchanges commute with every additive charge of two
identical systems with neutral labels. The charges need not commute with
one another. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def onRecord (L : Type*) [DecidableEq L] (A : Operator I) :=
  blockDiagonal fun _ : L => A

def inherited (L : Type*) [DecidableEq L] (A : Operator I) :=
  charge (onRecord L A)

omit [Fintype I] [Fintype L] [DecidableEq I] in
theorem identical (A : Operator I) (l b : L) (i j : I) :
    onRecord L A (i,l) (j,b)=if l=b then A i j else 0 := by
  simp [onRecord,blockDiagonal_apply]

omit [Fintype I] [Fintype L] in
theorem value (A : Operator I) (i j k h : I) (a b c d : L) :
    inherited L A ((i,a),(j,b)) ((k,c),(h,d))=
      if a=c ∧ b=d then A i k * (1:Operator I) j h+(1:Operator I) i k*A j h else 0 := by
  by_cases s : a=c <;> by_cases t : b=d <;>
    simp [inherited,charge,kroneckerMap_apply,identical,Matrix.one_apply,s,t]

omit [Fintype I] [Fintype L] in
theorem sys_value (A : Operator I) (x y : Pair I L) :
    inherited L A (systems x) (systems y)=inherited L A x y := by
  rcases x with ⟨⟨i,a⟩,⟨j,b⟩⟩
  rcases y with ⟨⟨k,c⟩,⟨h,d⟩⟩
  rw [systems,systems,value,value]
  simp only [mul_comm,add_comm]

omit [Fintype I] [Fintype L] in
theorem all_value (A : Operator I) (x y : Pair I L) :
    inherited L A (whole x) (whole y)=inherited L A x y := by
  rcases x with ⟨⟨i,a⟩,⟨j,b⟩⟩
  rcases y with ⟨⟨k,c⟩,⟨h,d⟩⟩
  rw [whole,whole,value,value]
  simp only [mul_comm,add_comm,and_comm]

omit [Fintype I] [Fintype L] in
theorem label_blocks (A : Operator I) (x y : Pair I L) (h : inherited L A x y≠0) :
    different x ↔ different y := by
  rcases x with ⟨⟨i,a⟩,⟨j,b⟩⟩
  rcases y with ⟨⟨k,c⟩,⟨l,d⟩⟩
  rw [value] at h
  obtain ⟨rfl,rfl⟩ : a=c ∧ b=d := by
    by_contra n
    exact h (if_neg n)
  exact Iff.rfl

theorem lawful (A : Operator I) :
    Commute (inherited L A) (memory I L) ∧ Commute (inherited L A) (phase I L) ∧
    Commute (inherited L A) (joint I L) := by
  have h : Commute (inherited L A) (memory I L) :=
    sign_stays (gate_commutes sys_twice sys_diff (sys_value A) (label_blocks A))
  have g : Commute (inherited L A) (phase I L) :=
    sign_stays (gate_commutes all_twice all_diff (all_value A) (label_blocks A))
  exact ⟨h,g,both h g⟩

end ClockFlow.Paired
