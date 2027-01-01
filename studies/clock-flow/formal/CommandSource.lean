import ClockFlow.CommandOverlap

/-! A single pure source and a sharp device per command that recover every visible matrix entry. -/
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

def origin (F : G → L → Operator I) (R : Operator I) (s : G) :=
  Unseen.source (small (F s) R)

def device (F : G → L → Operator I) (R : Operator I) (p : L) (s : G) :=
  Unseen.device (small (F s) R) p

theorem fixed (r : GroundRelation.density R) (e : consistent F R)
    (s₀ s : G) (p i : L) :
    device F R p s i*ket (∑ j, small (F s₀) R j)=ket (small (F s) R i) := by
  rw [same r.1.nonneg (e.2 s₀ s)]
  exact Unseen.selects (Unseen.factor_archive _ r.1.nonneg) (e.1 s) p i

theorem whole (r : GroundRelation.density R) (e : consistent F R) (s₀ : G) (p : L) :
    full (device F R p) (origin F R s₀) F R := by
  intro s t i j
  rw [origin,Unseen.source,Separated.between _ _ _ _ _ (fixed r e s₀ s p i)
    (fixed r e s₀ t p j),small,small,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (F s i),Repeat.root_gram r.1.nonneg]

theorem valid (r : GroundRelation.density R) (k : ∀ s, complete (F s))
    (e : consistent F R) (s : G) (p : L) :
    GroundRelation.density (origin F R s) ∧ Sharp (device F R p s) := by
  obtain ⟨d,x,_⟩ := Unseen.realized (Unseen.factor_archive _ r.1.nonneg)
    (e.1 s) (archive_density (k s) r) p
  exact ⟨x,d⟩

theorem conserving (r : GroundRelation.density R) (a : A.IsHermitian)
    (x : Commute A R) (z : ∀ s i, Commute A (F s i)) (s : G) (p : L) :
    balance A A * origin F R s=0 ∧ ∀ i, Commute (balance A A) (device F R p s i) :=
  Unseen.conserve a a
    (fun i => ((z s i).mul_right (sqrt_commutes r.1 x.symm).symm).eq) p

end ClockFlow.Commands
