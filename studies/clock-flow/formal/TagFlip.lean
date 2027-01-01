import ClockFlow.TagCertain
import ClockFlow.BasisExchange

/-! An internal bit at every energy. The command flips that bit
without exchanging energy. The mismatch reads zero off and one on. -/
noncomputable section
namespace ClockFlow.Tag
open Matrix Finset
open Conserving
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
  {M N : Matrix I J ℂ} {A B C X Y U V P F : Operator I}
  {Q G : Operator J} {K : L → Operator I}
variable [DecidableEq I]

open Snapshot

def bit (I : Type*) [DecidableEq I] :=
  (1:Operator I) ⊗ₖ readout false

def flip (I : Type*) [DecidableEq I] :=
  (1:Operator I) ⊗ₖ swap false true

theorem bit_sharp (I : Type*) [DecidableEq I] [Fintype I] : IsStarProjection (bit I) :=
  joint (show IsStarProjection (1:Operator I) from ⟨mul_one _,star_one _⟩)
    ⟨readout_square _,readout_adj _⟩

theorem flip_unit (I : Type*) [DecidableEq I] [Fintype I] :
    flip I ∈ unitary (Operator (I × Bool)) := by
  have r : (flip I)ᴴ * flip I=1 := by
    rw [flip,conjTranspose_kronecker,← mul_kronecker_mul,conjTranspose_one,
      Matrix.mul_one,before (swap_unit _ _),one_kronecker_one]
  exact unitary.mem_iff.mpr ⟨r,Matrix.mul_eq_one_comm.mp r⟩

theorem untouched (A : Operator I) (T : Operator Bool) :
    Commute (A ⊗ₖ (1:Operator Bool)) ((1:Operator I) ⊗ₖ T) := by
  rw [Commute,SemiconjBy,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

theorem anti (I : Type*) [DecidableEq I] [Fintype I] :
    (1-bit I)*flip I=flip I*bit I := by
  have a : (readout true + readout false)=(1:Operator Bool) := by
    ext i j : 1
    cases i <;> cases j <;> simp [readout]
  have b : readout true * swap false true=swap false true * readout false := by
    ext i j : 1
    cases i <;> cases j <;> simp [readout,swap]
  have c : ((1:Operator I) ⊗ₖ readout true)=1-bit I := by
    rw [eq_sub_iff_add_eq,bit,← kronecker_add,a,one_kronecker_one]
  rw [← c,bit,flip,← mul_kronecker_mul,← mul_kronecker_mul,b]

theorem bit_test (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] (A : Operator I) :
    Commute (A ⊗ₖ (1:Operator Bool)) (bit I) ∧
    Commute (A ⊗ₖ (1:Operator Bool)) (flip I) ∧
    report (bit I) (bit I) (bell (I × Bool)) (singleOp 1)=0 ∧
    report (bit I) (bit I) (bell (I × Bool)) (singleOp (flip I))=1 :=
  ⟨untouched _ _,untouched _ _,bell_off _,
    (certain (bit_sharp _) (single_complete (flip_unit _))).mpr fun _ => anti _⟩

end ClockFlow.Tag
