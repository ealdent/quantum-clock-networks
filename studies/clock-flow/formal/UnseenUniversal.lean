import ClockFlow.UnseenRoot

/-! The only obstruction with this hidden reference is coherence of
the reduced notebook. One device works for every inherited stationary
charge at once. -/
noncomputable section
namespace ClockFlow.Unseen
open Matrix Finset Conserving
open Order (archive archive_block archive_density charge_herm)
open Tag (ket state balance balance_herm zero_sector complete)
open Partition (Sharp Pieces fill quiet)
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker
variable {I J L D : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L] {R U A : Operator I} {B : Operator J} {X : Operator (I × L)}
  {S Z : Operator (I × J)} {K : L → Operator I} {C : L → Operator (I × J)}
  {M : L → Matrix I J ℂ} {V W : Matrix I J ℂ}

theorem hidden_iff [Nonempty L] (x : GroundRelation.density X) :
    possible (I × L) X ↔ scalarQuiet X := by
  constructor
  · rintro ⟨C,S,c,_,e⟩
    exact necessary c e
  intro q
  exact ⟨_,_,realized (gives x.1.nonneg) q x (Classical.arbitrary L)⟩

theorem universal [Nonempty L] (x : GroundRelation.density X) (q : scalarQuiet X) :
    ∃ (C : L → Operator (I × (I × L))), ∃ S,
      Sharp C ∧ GroundRelation.density S ∧ matchesAll C S X ∧
        ∀ A : Operator I, A.IsHermitian → Commute (lift L A) X →
          balance A (lift L A)*S=0 ∧ ∀ i, Commute (balance A (lift L A)) (C i) := by
  let p := Classical.arbitrary L
  obtain ⟨c,r,e⟩ := realized (gives x.1.nonneg) q x p
  refine ⟨_,_,c,r,e,?_⟩
  intro A a k
  exact conserve a (charge_herm fun _ => a) (stationary x.1.nonneg k) p

def small (K : L → Operator I) (R : Operator I) (i : L) := K i * CFC.sqrt R

omit [DecidableEq L] [Fintype L] in
theorem factor_archive (K : L → Operator I) (r : 0≤R) : factors (small K R) (archive K R) := by
  intro a b
  rw [small,small,built,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (K a),
    Repeat.root_gram r]

theorem on_system [Nonempty L] (k : complete K) (r : GroundRelation.density R) :
    possible I (archive K R) ↔ ∀ i j, i≠j → trace (K i*R*(K j)ᴴ)=0 := by
  simp_rw [← built]
  constructor
  · rintro ⟨C,S,c,_,e⟩
    exact necessary c e
  intro h
  exact ⟨_,_,realized (factor_archive K r.1.nonneg) h (archive_density k r)
    (Classical.arbitrary L)⟩

end ClockFlow.Unseen
