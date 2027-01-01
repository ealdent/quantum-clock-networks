import ClockFlow.MirrorControl

/-! A single visible test per command decides equality of the entire accessible output. -/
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

omit [DecidableEq I] [DecidableEq L] [Fintype L] in
theorem reduce (K : L → Operator I) (S : Operator (I × J)) :
    seen (archive (lift J K) S)=archive K (forget S) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 1
  change forget (block (archive (lift J K) S) a b) i j=block (archive K (forget S)) a b i j
  rw [Unseen.built,Unseen.built]
  change forget (here J (K a)*S*(here J (K b))ᴴ) i j=_
  rw [adj,right,left]

omit [DecidableEq L] [Fintype L] in
theorem copy_output (s : S.IsHermitian) (h : copies U C S) (K T : L → Operator I) :
    rival K T C S=archive (through K T U) (forget S) := by
  rw [rival,← reduce]
  apply congrArg seen
  apply SourceSign.archive_of_columns s
  intro i
  change _=here J (through K T U i)*S
  rw [← controlled,through,through,Coherence.superpose,Coherence.superpose,
    Matrix.smul_mul,Matrix.smul_mul]
  split
  · rw [Matrix.mul_assoc,Matrix.mul_assoc,show remote I C*S=here J U*S from h]
  rfl

theorem perfect (s : 0≤S) : error U C S=0 ↔ copies U C S := by
  rw [error,div_eq_zero_iff,or_iff_left (by norm_num),Tag.weight_zero,
    Repeat.gram_kernel,Repeat.root_gram s,Matrix.sub_mul,sub_eq_zero,copies,eq_comm]

omit [DecidableEq L] in
theorem reads (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (r : 0≤R) (s : 0≤S) (h : forget S=R) :
    rival K T C S=archive (through K T U) R ↔ copies U C S := by
  constructor
  · intro y
    apply (perfect s).mp
    rw [← probability k t u s,y,PhaseLaw.zero k t u r]
  intro m
  rw [copy_output (nonneg_iff_posSemidef.mp s).isHermitian m,h]

omit [DecidableEq L] in
theorem one_question (k : complete K) (t : complete T) (u : U ∈ unitary (Operator I))
    (r : 0≤R) (s : 0≤S) (h : forget S=R) :
    dot (rival K T C S) (reject K T U)=0 ↔
    rival K T C S=archive (through K T U) R := by
  rw [probability k t u s,perfect s,reads k t u r s h]

end ClockFlow.MirrorOrder
