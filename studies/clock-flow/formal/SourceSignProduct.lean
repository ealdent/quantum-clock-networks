import ClockFlow.SourceSignRequired

/-! Four orthogonal pure outputs allow a resident to measure the frequency of sign errors directly. -/
noncomputable section
namespace ClockFlow.SourceSign
open Matrix Finset Conserving
open Order (archive archive_density)
open Coherence (blend superpose actual copy system witness)
open Commands (total)
open Partition (Sharp)
open Interference (reading proposed Answers)
open Shifts
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
  {R A U : Operator I} {K T : L → Operator I} {z : ℂ}

open Order (stack)

theorem disjoint {s t : Bool} (h : s≠t) (X Y : Operator Cell) :
    read s X*read t Y=0 := by
  unfold read archive
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stack _)ᴴ,orthogonal h]
  simp

theorem product (a b s t : Bool) :
    output a s*output b t=if a=b ∧ s=t then output a s else 0 := by
  by_cases h : s=t
  · subst t
    rw [output,output,Coherence.lift_mul (complete s)]
    have w : seed a*seed b=if a=b then seed a else 0 := by
      cases a <;> cases b <;> simp [seed,input,upper,ray]
    rw [w]
    by_cases e : a=b
    · rw [if_pos e,if_pos ⟨e,rfl⟩]
    rw [if_neg e,if_neg (fun f => e f.1)]
    simp [archive]
  rw [if_neg (fun f => h f.2)]
  exact disjoint h _ _

def test := output true true+output false false

theorem test_sharp : IsStarProjection test := by
  constructor
  · change test*test=test
    simp [test,Matrix.add_mul,Matrix.mul_add,product]
  change testᴴ=test
  rw [test,conjTranspose_add,(valid _ _).1.isHermitian.eq,(valid _ _).1.isHermitian.eq]

theorem test_here : Commute (system (H ())) test := by
  have z : system (H ())*test=0 := by rw [test,Matrix.mul_add,zero,zero,add_zero]
  have x := congrArg Matrix.conjTranspose z
  have h : (system (H ()))ᴴ=system (H ()) := by
    rw [system,blockDiagonal_conjTranspose]
    exact congrArg blockDiagonal (funext fun _ => Coherence.balanced_charge.eq)
  rw [conjTranspose_mul,h,show testᴴ=test from test_sharp.isSelfAdjoint,conjTranspose_zero] at x
  exact z.trans x.symm

theorem reads (b d : Bool) :
    Answer.dot (output b d) test=if b=d then 1 else 0 := by
  rw [Answer.dot,test,Matrix.mul_add,product,product]
  cases b <;> cases d <;> simp [(valid _ _).2]

end ClockFlow.SourceSign
