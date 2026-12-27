import ClockFlow.PairedCopies

/-! An exchange of the remaining systems asks how much two different
label sectors overlap. Exchanging the whole archives measures the squared
size of the blocks joining different labels. -/
noncomputable section
namespace ClockFlow.Paired
open Matrix Finset Conserving Order
open Answer (dot dot_symm)
open Recall (effect mass add_score scale_score dot_max)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L D : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R S A B P Q U : Operator I} {K T C W : L → Operator I} {H : D → Operator I}

def outside (u : L → L → ℝ) := ∑ a, ∑ b, if a≠b then u a b else 0
def common (K : L → Operator I) (R : Operator I) :=
  outside fun a b => dot (Partition.branch K R a) (Partition.branch K R b)
def cross (K : L → Operator I) (R : Operator I) :=
  outside fun a b => Tag.weight (K a*R*(K b)ᴴ)

theorem read_system (K : L → Operator I) (R : Operator I) :
    dot (gate systems different) (archive K R ⊗ₖ archive K R)=common K R := by
  rw [gate_trace]
  simp only [Fintype.sum_prod_type,different,kroneckerMap_apply,systems,archive_block]
  rw [reorder,common,outside]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases n : a≠b
  · simp only [if_pos n]
    exact overlap _ _
  simp [n]

theorem read_both (K : L → Operator I) (r : R.IsHermitian) :
    dot (gate whole different) (archive K R ⊗ₖ archive K R)=cross K R := by
  rw [gate_trace]
  simp only [Fintype.sum_prod_type,different,kroneckerMap_apply,whole,archive_block]
  rw [reorder,cross,outside]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases n : a≠b
  · simp only [if_pos n]
    have q : K b*R*(K a)ᴴ=(K a*R*(K b)ᴴ)ᴴ := by
      simp only [conjTranspose_mul,conjTranspose_conjTranspose,r.eq,Matrix.mul_assoc]
    simp_rw [q]
    exact size _
  simp [n]

end ClockFlow.Paired
