import ClockFlow.RemoteStationary

/-! Necessary and sufficient condition at a specified visible marginal. A hidden copy suffices. -/
noncomputable section
namespace ClockFlow.Remote
open Matrix Finset Conserving
open Order (archive gram branches preserves)
open Tag (ket complete balance)
open Partition (branch unread)
open Unseen (forget common)
open Separated (remote)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D G : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R B A : Operator I} {S : Operator (I × J)}
  {K : L → Operator I} {W : L → Operator J} {H : D → Operator I}
  {F : G → L → Operator I} {V : G → L → Operator J}

def allowed (J : Type*) [Fintype J] [DecidableEq J]
    (F : G → L → Operator I) (R B : Operator I) :=
  ∃ (V : G → L → Operator J) (S : Operator (I × J)),
    GroundRelation.density S ∧ forget S=B ∧ (∀ s, complete (V s)) ∧ fits V S F R

omit [DecidableEq L] in
theorem necessary (z : allowed J F R B) (s : G) : unread (F s) R=B := by
  obtain ⟨V,S,_,c,w,e⟩ := z
  exact (equal_marginal w e s).trans c

theorem equivalent (s₀ : G) (p : L) (r : GroundRelation.density R)
    (k : ∀ s, complete (F s)) :
    allowed I F R B ↔ ∀ s, unread (F s) R=B := by
  refine ⟨necessary,fun b => ?_⟩
  obtain ⟨v,f,_,W,e,w,_⟩ := construct (H:=fun _ : Empty => (0:Operator I))
    s₀ p r k b (fun d => d.elim) (fun d => d.elim) (fun _ d => d.elim)
  exact ⟨W,_,v,f,w,e⟩

theorem possible (s₀ : G) (p : L) (r : GroundRelation.density R)
    (k : ∀ s, complete (F s)) :
    (∃ B, allowed I F R B) ↔ ∀ s t, unread (F s) R=unread (F t) R := by
  constructor
  · rintro ⟨B,z⟩ s t
    exact (necessary z s).trans (necessary z t).symm
  exact fun b => ⟨_,(equivalent s₀ p r k).mpr fun s => b s s₀⟩

theorem include_idle (s₀ : G) (p : L) (r : GroundRelation.density R)
    (k : ∀ s, complete (F s)) (e : unread (F s₀) R=R) :
    (∃ B, allowed I F R B) ↔ allowed I F R R := by
  constructor
  · intro z
    exact (equivalent s₀ p r k).mpr fun s => ((possible s₀ p r k).mp z s s₀).trans e
  exact fun z => ⟨_,z⟩

end ClockFlow.Remote
