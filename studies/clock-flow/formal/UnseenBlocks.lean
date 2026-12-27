import ClockFlow.PartitionCriteria

/-! Keep the entire observable system and notebook, but allow an
inaccessible factor with a specified dimension. Compare all visible
matrix elements, including the off-diagonal record blocks. -/
noncomputable section
namespace ClockFlow.Unseen
open Matrix Finset Conserving
open Order (archive archive_block archive_density charge_herm)
open Tag (ket state balance balance_herm zero_sector complete)
open Partition (Sharp Pieces fill quiet)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R U A : Operator I} {B : Operator J} {X : Operator (I × L)}
  {S Z : Operator (I × J)} {K : L → Operator I} {C : L → Operator (I × J)}
  {M : L → Matrix I J ℂ} {V W : Matrix I J ℂ}

def block (X : Operator (I × L)) (a b : L) : Operator I :=
  Matrix.of fun i j => X (i,a) (j,b)

def forget (S : Operator (I × J)) : Operator I :=
  Matrix.of fun i j => ∑ h, S (i,h) (j,h)

def matchesAll (C : L → Operator (I × J)) (S : Operator (I × J)) (X : Operator (I × L)) :=
  ∀ a b, forget (C a*S*(C b)ᴴ)=block X a b

def possible (J : Type*) [Fintype J] [DecidableEq J] (X : Operator (I × L)) :=
  ∃ (C : L → Operator (I × J)), ∃ S, Sharp C ∧ GroundRelation.density S ∧ matchesAll C S X

def quietFit (J : Type*) [Fintype J] [DecidableEq J] (X : Operator (I × L)) :=
  ∃ (C : L → Operator (I × J)), ∃ S, Sharp C ∧ GroundRelation.density S ∧ quiet C S ∧ matchesAll C S X

def scalarQuiet (X : Operator (I × L)) := ∀ a b, a≠b → trace (block X a b)=0
def noCross (X : Operator (I × L)) := ∀ a b, a≠b → block X a b=0
def factors (M : L → Matrix I J ℂ) (X : Operator (I × L)) :=
  ∀ a b, M a*(M b)ᴴ=block X a b

omit [DecidableEq I] [DecidableEq J] in
theorem trace_forget (S : Operator (I × J)) : trace (forget S)=trace S := by
  simp only [trace,diag_apply,forget,of_apply,Fintype.sum_prod_type]

omit [DecidableEq I] [DecidableEq L] in
theorem trace_blocks (X : Operator (I × L)) : (∑ a, trace (block X a a))=trace X := by
  simp only [trace,diag_apply,block,of_apply,Fintype.sum_prod_type]
  rw [sum_comm]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem built (K : L → Operator I) (R : Operator I) (a b : L) :
    block (archive K R) a b=K a*R*(K b)ᴴ := by
  ext i j : 1
  exact archive_block K R _ _ _ _

end ClockFlow.Unseen
