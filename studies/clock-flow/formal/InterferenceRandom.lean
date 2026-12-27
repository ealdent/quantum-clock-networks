import ClockFlow.InterferenceClock
import ClockFlow.PairedMarginals

/-! A randomly resampled answer phase kills exactly the information in the off-diagonal command blocks. -/
noncomputable section
namespace ClockFlow.Interference
open Matrix Finset Conserving
open Order (archive)
open Tag (ket state weight complete)
open Partition (Sharp)
open Commands (total records)
open Repeat (bit)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
  {R A U V : Operator I} {S : Operator J}
  {K T : L → Operator I} {C E : L → Operator J}
  {P Q : Operator L}

open Coherence (blend)

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem cell (K T : L → Operator I) (R : Operator I) (s t : Bool) (i j : L) :
    book K T R (s,i) (t,j)=
      (1/2:ℂ)*cross (if s then K else T) (if t then K else T) R i j := by
  cases s <;> cases t <;>
    simp only [book,reduced,of_apply,Unseen.built,Coherence.superpose,if_true,Bool.false_eq_true,
      if_false,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
      smul_eq_mul,cross,← mul_assoc,Commands.half]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem other (h : R.IsHermitian) (K T : L → Operator I) :
    cross T K R=(cross K T R)ᴴ := by
  ext i j : 1
  rw [conjTranspose_apply,cross,cross,of_apply,of_apply,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_mul,h.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]

omit [DecidableEq I] [DecidableEq L] [Fintype L] [DecidableEq J] in
theorem random (r : R.IsHermitian) (a : cross K K R=cross C C S)
    (b : cross T T R=cross E E S) (z : cross K T R=0) :
    book K T R=blend (1/2) (book C E S) (book (fun i => -C i) E S) := by
  have u : cross T K R=0 := by rw [other r K T,z,conjTranspose_zero]
  ext ⟨s,i⟩ ⟨t,j⟩ : 1
  rw [blend,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
    Complex.real_smul,Complex.real_smul,cell,cell,cell]
  cases s <;> cases t <;>
    simp only [Bool.false_eq_true,if_true,if_false,a,b,z,u,zero_apply] <;>
    simp only [cross,of_apply,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,
      neg_neg,trace_neg,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_ofNat] <;> ring

end ClockFlow.Interference
