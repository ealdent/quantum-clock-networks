import ClockFlow.RemoteMirror

/-! Match Kᵢ √R on the right of the same √B for every setting, without assuming invertibility. -/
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

def target (K : L → Operator I) (R : Operator I) (i : L) := (K i*CFC.sqrt R)ᴴ

omit [DecidableEq L] in
theorem target_gram (K : L → Operator I) (r : 0≤R) :
    gram (target K R)=unread K R := by
  apply sum_congr rfl
  intro i _
  rw [target,conjTranspose_conjTranspose,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (K i),Repeat.root_gram r]
  rfl

omit [DecidableEq L] [Fintype L] in
theorem target_charge (a : ∀ d, (H d).IsHermitian)
    (r : GroundRelation.density R) (c : ∀ d, Commute (H d) R)
    (h : ∀ d i, Commute (H d) (K i)) :
    preserves H (fun d (_ : L) => H d) (target K R) :=
  fun d i => (Order.reverse (a d) (a d)
    ((h d i).mul_right (sqrt_commutes r.1 (c d).symm).symm).eq).symm

theorem factor (a : ∀ d, (H d).IsHermitian)
    (r : GroundRelation.density R) (c : ∀ d, Commute (H d) R)
    (h : ∀ d i, Commute (H d) (K i)) (b : unread K R=B) (p : L) :
    ∃ N : L → Operator I, complete N ∧ (∀ d i, Commute (H d) (N i)) ∧
      ∀ i, CFC.sqrt B * (N i)ᴴ=K i*CFC.sqrt R := by
  have t := target_charge a r c h
  have g := (target_gram K r.1.nonneg).trans b
  have z : ∀ d, (fun d (_ : L) => H d) d p=H d := fun _ => rfl
  have m := Order.factor (p:=p) z a (fun d _ => a d) t (Order.root_commutes t a (fun d _ => a d))
  obtain ⟨U,u,v⟩ := m.mpr (Order.root_square _).symm
  refine ⟨_,Order.built_complete p u.1,Order.built_preserves (p:=p) z u,?_⟩
  intro i
  have e := congrArg Matrix.conjTranspose (v i)
  rw [g,conjTranspose_mul,show (CFC.sqrt B)ᴴ=CFC.sqrt B from
    IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _),target,conjTranspose_conjTranspose] at e
  exact e

end ClockFlow.Remote
