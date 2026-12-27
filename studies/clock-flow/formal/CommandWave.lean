import ClockFlow.CommandDecision
import ClockFlow.CoherenceStationary

/-! Measure a normalized coherent combination of notebook labels, leaving the whole system alone. -/
noncomputable section
namespace ClockFlow.Commands
open Matrix Finset Conserving
open Order (archive archive_density)
open Tag (ket state complete balance)
open Partition (Sharp)
open Unseen (forget scalarQuiet small)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {F : G → L → Operator I} {C : G → L → Operator J}
  {Y : Operator (I × J)} {P : G → L → Operator (I × J)}

open Coherence (rangeTest range_sharp)
open Order (stack)
open Answer (dot)

def wave (I : Type*) [DecidableEq I] (f : L → ℂ) (i : L) := f i • (1:Operator I)

def test (I : Type*) [DecidableEq I] [Fintype I] (f : L → ℂ) :=
  rangeTest (wave I f)

omit [DecidableEq L] in
theorem unit (f : L → ℂ) (n : ∑ i, star (f i)*f i=1) (I : Type*) [DecidableEq I] [Fintype I] :
    complete (wave I f) := by
  simp only [complete,wave,conjTranspose_smul,conjTranspose_one,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,smul_smul]
  simp_rw [mul_comm (f _) (star _)]
  rw [← Finset.sum_smul,n,one_smul]

omit [DecidableEq L] in
theorem sharp (f : L → ℂ) (n : ∑ i, star (f i)*f i=1) (I : Type*) [DecidableEq I] [Fintype I] :
    IsStarProjection (test I f) := range_sharp (unit f n I)

theorem access (f : L → ℂ) (b : A.IsHermitian) :
    Commute (blockDiagonal (fun _ : L => A)) (test I f) :=
  Coherence.range_commutes b (fun i => (Commute.one_right A).smul_right (f i))

omit [DecidableEq L] [Fintype L] in
theorem local_shape (f : L → ℂ) :
    test I f=(1:Operator I) ⊗ₖ (Matrix.of fun i j => f i*star (f j)) := by
  ext ⟨x,i⟩ ⟨y,j⟩ : 1
  simp [test,rangeTest,Matrix.mul_apply,stack,wave,
    Matrix.one_apply,kroneckerMap_apply,ite_mul,mul_ite]
  by_cases e : x=y
  · simp [e]
  simp [e,Ne.symm e]

end ClockFlow.Commands
