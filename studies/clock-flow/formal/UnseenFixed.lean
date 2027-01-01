import ClockFlow.UnseenConservation

/-! A unitary unresolved sum that preserves the source permits a
fixed purification independent of the table. Only the decoder changes. -/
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

def common (R : Operator I) := state (CFC.sqrt R)
def aligned (K : L → Operator I) (R U : Operator I) (i : L) := small K R i*Uᴴ

omit [DecidableEq L] [Fintype L] in
theorem aligned_factors (K : L → Operator I) (r : 0≤R) (u : U ∈ unitary (Operator I)) :
    factors (aligned K R U) (archive K R) := by
  intro i j
  rw [aligned,aligned,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ Uᴴ U,before u,Matrix.mul_one,factor_archive K r i j]

omit [DecidableEq L] in
theorem common_input (t : ∑ i, K i=U) (r : 0≤R) (u : U ∈ unitary (Operator I))
    (c : Commute U R) : source (aligned K R U)=common R := by
  unfold source aligned small common
  rw [← Matrix.sum_mul,← Matrix.sum_mul,t,← (sqrt_commutes (nonneg_iff_posSemidef.mp r) c.symm).eq,
    Matrix.mul_assoc,after u,Matrix.mul_one]

omit [DecidableEq L] in
theorem aligned_stays (t : ∑ i, K i=U) (r : 0≤R)
    (a : A.IsHermitian) (x : Commute A R) (k : ∀ i, Commute A (K i)) (i : L) :
    Commute A (aligned K R U i) := by
  have h : Commute A U := by
    rw [← t,Commute,SemiconjBy,Matrix.mul_sum,Matrix.sum_mul]
    exact sum_congr rfl fun j _ => (k j).eq
  exact ((k i).mul_right (sqrt_commutes (nonneg_iff_posSemidef.mp r) x.symm).symm).mul_right
    (Order.reverse a a h.eq).symm

theorem same_source [Nonempty L] (r : GroundRelation.density R)
    (t : ∑ i, K i=U) (u : U ∈ unitary (Operator I)) (c : Commute U R)
    (k : complete K) (q : scalarQuiet (archive K R)) :
    GroundRelation.density (common R) ∧
    ∃ C : L → Operator (I × I), Sharp C ∧ matchesAll C (common R) (archive K R) ∧
      ∀ A : Operator I, A.IsHermitian → Commute A R → (∀ i, Commute A (K i)) →
        balance A A*common R=0 ∧ ∀ i, Commute (balance A A) (C i) := by
  let p := Classical.arbitrary L
  obtain ⟨d,s,e⟩ := realized (aligned_factors K r.1.nonneg u) q (archive_density k r) p
  have h := common_input t r.1.nonneg u c
  rw [h] at s e
  refine ⟨s,_,d,e,?_⟩
  intro A a x z
  rw [← h]
  exact conserve a a (fun i => (aligned_stays t r.1.nonneg a x z i).eq) p

end ClockFlow.Unseen
