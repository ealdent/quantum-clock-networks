import ClockFlow.CommandWave

/-! Pull the notebook test back to a single amplitude on the input. -/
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

open Coherence (rangeTest compress superpose)
open Order (stack)
open Answer (dot)

def amplitude (f : L → ℂ) (K : L → Operator I) := ∑ i, star (f i) • K i

omit [DecidableEq L] in
theorem wave_overlap (f : L → ℂ) (K : L → Operator I) :
    (stack (wave I f))ᴴ * stack K=amplitude f K := by
  ext i j : 1
  simp [stack,amplitude,wave,Matrix.mul_apply,Matrix.one_apply,Matrix.sum_apply,
    Fintype.sum_prod_type,apply_ite (starRingEnd ℂ),ite_mul]

omit [DecidableEq L] in
theorem acceptance (f : L → ℂ) (K : L → Operator I) (R : Operator I) :
    dot (archive K R) (test I f)=(trace (channel (amplitude f K) R)).re := by
  rw [compress,test,rangeTest,← wave_overlap,dot,channel,conjTranspose_mul,
    conjTranspose_conjTranspose,trace_mul_cycle,trace_mul_comm R]
  simp only [Matrix.mul_assoc]

def sign (b : Bool) : ℂ := if b then 1 else -1

def dark (L : Type*) [Fintype L] (i : Bool × L) :=
  Tag.factor Bool * (star (Tag.factor L) * sign i.1)

theorem scale (L : Type*) [Fintype L] :
    star (Tag.factor L)*Tag.factor L=(Fintype.card L:ℂ)⁻¹ := by
  have q := Complex.normSq_eq_conj_mul_self (z:=Tag.factor L)
  rw [Tag.factor_square,Complex.ofReal_inv,Complex.ofReal_natCast,starRingEnd_apply] at q
  exact q.symm

theorem half : star (Tag.factor Bool)*Tag.factor Bool=1/2 := by
  rw [scale]; norm_num

end ClockFlow.Commands
