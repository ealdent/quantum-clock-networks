import ClockFlow.MirrorSeen

/-! Rejection on a hidden competitor is a probability on the resident's system and notebook alone. -/
noncomputable section
namespace ClockFlow.MirrorOrder
open Matrix Finset Conserving
open Order (archive stack)
open Tag (complete weight balance ket)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {K T : L → Operator I}
  {S : Operator (I × J)} {U V R A B : Operator I} {C E : Operator J}
  {F : G → Operator I} {Z : G → Operator J}
open Unseen (block)
open Tag (lift)
open Answer (dot)
open PhaseLaw (through reject)

def rival (K T : L → Operator I) (C : Operator J) (S : Operator (I × J)) :=
  seen (archive (through (lift J K) (lift J T) (remote I C)) S)

def error (U : Operator I) (C : Operator J) (S : Operator (I × J)) :=
  weight ((here J U-remote I C)*CFC.sqrt S)/4

theorem local_unit (J : Type*) [Fintype J] [DecidableEq J] (u : U ∈ unitary (Operator I)) :
    here J U ∈ unitary (Operator (I × J)) := by
  apply unitary.mem_iff.mpr
  change (here J U)ᴴ*here J U=1 ∧ here J U*(here J U)ᴴ=1
  rw [adj,local_mul,local_mul,before u,after u,here,one_kronecker_one]
  exact ⟨rfl,rfl⟩

omit [DecidableEq I] [Fintype I] in
theorem local_scale (J : Type*) [DecidableEq J] (A : Operator I) (z : ℂ) :
    here J (z • A)=z • here J A := by
  ext i j : 1
  simp [here,kroneckerMap_apply,mul_assoc]

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem controlled (K T : L → Operator I) (U : Operator I) (J : Type*) [Fintype J]
    [DecidableEq J] (i : Bool × L) :
    through (lift J K) (lift J T) (here J U) i=here J (through K T U i) := by
  rw [through,through,Coherence.superpose,Coherence.superpose,local_scale]
  split
  · exact congrArg (Tag.factor Bool • ·) (local_mul _ _ _)
  rfl

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem local_test (K T : L → Operator I) (U : Operator I) (J : Type*) [Fintype J]
    [DecidableEq J] (a b : Bool × L) :
    block (reject (lift J K) (lift J T) (here J U)) a b=here J (block (reject K T U) a b) := by
  have h : -here J U=here J (-U) := by
    simpa using (local_scale J U (-1)).symm
  rw [reject,reject,h,range_blocks,range_blocks,controlled,controlled,adj,local_mul]

omit [DecidableEq L] in
theorem probability (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (s : 0≤S) (C : Operator J) :
    dot (rival K T C S) (reject K T U)=error U C S := by
  rw [rival,only_here _ _ _ (local_test K T U J),
    PhaseLaw.score (Tag.lift_complete J k) (Tag.lift_complete J t) (local_unit J u) s]
  rfl

end ClockFlow.MirrorOrder
