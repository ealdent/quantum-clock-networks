import ClockFlow.MirrorCertainty

/-! Every complete calibrated readout gives the same decision, even with arbitrary inaccessible dimension and mixed extensions. -/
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

def recordFits (K T : L → Operator I) (F : G → Operator I) (Z : G → Operator J)
    (S : Operator (I × J)) :=
  ∀ w : List G, rival K T (word Z w) S=archive (through K T (word F w)) (forget S)

omit [DecidableEq L] in
theorem resident (f : ∀ i, F i ∈ unitary (Operator I)) (z : ∀ i, Z i ∈ unitary (Operator J))
    (k : complete K) (t : complete T) (s : 0≤S) (r : 0≤forget S) :
    recordFits K T F Z S ↔ pairs F Z S := by
  rw [← classification s f z]
  constructor
  · exact fun h w => visible_of ((reads k t (allowed f w) r s rfl).mp (h w))
  exact fun h w => copy_output (nonneg_iff_posSemidef.mp s).isHermitian
    (force s (allowed f w) (allowed z w) (h w)) _ _

omit [DecidableEq L] in
theorem criterion (f : ∀ i, F i ∈ unitary (Operator I)) (k : complete K) (t : complete T)
    (r : GroundRelation.density R) :
    (∃ (S : Operator (I × I)) (Z : G → Operator I), GroundRelation.density S ∧
      forget S=R ∧ (∀ i, Z i ∈ unitary (Operator I)) ∧ recordFits K T F Z S) ↔
    PhaseLaw.compatible F R := by
  constructor
  · rintro ⟨S,Z,s,h,z,p⟩
    have q := (resident f z k t s.1.nonneg (by rw [h]; exact r.1.nonneg)).mp p
    rw [← h]
    exact necessary s.1.nonneg f z q
  intro h
  have a := Remote.common_ok r
  have z := fun i => transposed (f i)
  refine ⟨_,_,a.1,a.2,z,?_⟩
  apply (resident f z k t a.1.1.nonneg (by rw [a.2]; exact r.1.nonneg)).mpr
  exact restrict ((attainable r f).mpr h)

theorem reassigned (f : ∀ i, F i ∈ unitary (Operator I))
    (h : ∀ i, Commute (F i) R) (r : GroundRelation.density R) (w : List G) :
    (word F w)ᵀ ∈ unitary (Operator I) ∧ copies (word F w) (word F w)ᵀ (common R) :=
  ⟨transposed (allowed f w),transport r.1 (central h w)⟩

end ClockFlow.MirrorOrder
