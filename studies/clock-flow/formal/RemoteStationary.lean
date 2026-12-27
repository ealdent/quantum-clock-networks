import ClockFlow.RemoteCross

/-! Realization with one balanced source and local conserving unitaries using a neutral pointer. -/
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

def equipment (H : D → Operator I) (p : L) (W : L → Operator I) :=
  ∃ Z, Order.legal (fun d (_ : L) => (H d)ᵀ) Z ∧ branches p Z=W

omit [DecidableEq L] in
theorem fixed_charge (a : ∀ d, (H d).IsHermitian)
    (r : GroundRelation.density R) (c : ∀ d, Commute (H d) R)
    (h : ∀ d i, Commute (H d) (K i)) (b : unread K R=B) (d : D) :
    balance (H d) (H d)*common B=0 := by
  have g := (target_gram K r.1.nonneg).trans b
  have m := Order.root_commutes (target_charge a r c h) a (fun d _ => a d) d
  rw [g] at m
  exact (Tag.stationary (a d) (a d) m.symm.eq).1

theorem construct (s₀ : G) (p : L) (r : GroundRelation.density R)
    (k : ∀ s, complete (F s)) (b : ∀ s, unread (F s) R=B)
    (a : ∀ d, (H d).IsHermitian) (c : ∀ d, Commute (H d) R)
    (h : ∀ s d i, Commute (H d) (F s i)) :
    GroundRelation.density (common B) ∧ forget (common B)=B ∧
    (∀ d, balance (H d) (H d)*common B=0) ∧
    ∃ V : G → L → Operator I, fits V (common B) F R ∧
      (∀ s, complete (V s)) ∧ (∀ s, equipment H p (V s)) ∧
      ∀ s d i, Commute (H d)ᵀ (V s i) := by
  have q := density (k s₀) r
  rw [b s₀] at q
  have v := common_ok q
  choose N m x e using fun s => factor a r c (h s) (b s) p
  exact ⟨v.1,v.2,fixed_charge a r c (h s₀) (b s₀),_,
    cross r.1.nonneg N e,fun s => mirror_ok (m s),
    fun s => implement_mirror (m s) a (x s) p,
    fun s d => mirror_preserves (a d) (x s d)⟩

end ClockFlow.Remote
