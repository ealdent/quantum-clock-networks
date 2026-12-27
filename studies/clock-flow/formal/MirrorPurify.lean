import ClockFlow.MirrorOrder

/-! One fixed balanced pure source supplies all the opposite-side actions at once. -/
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

theorem transposed (u : U ∈ unitary (Operator I)) :
    Uᵀ ∈ unitary (Operator I) := by
  apply unitary.mem_iff.mpr
  change (Uᴴ)ᵀ*Uᵀ=1 ∧ Uᵀ*(Uᴴ)ᵀ=1
  rw [← Matrix.transpose_mul,← Matrix.transpose_mul,before u,after u,transpose_one]
  exact ⟨rfl,rfl⟩

theorem transport (r : R.PosSemidef) (u : Commute U R) :
    copies U Uᵀ (common R) := by
  have z := Tag.ket_product U 1 (CFC.sqrt R)
  rw [transpose_one,Matrix.mul_one] at z
  rw [copies,common,Tag.state,← Matrix.mul_assoc,← Matrix.mul_assoc,remote,here,
    Tag.ket_product,z,Matrix.one_mul,(sqrt_commutes r u.symm).eq]

theorem pure (r : GroundRelation.density R) (a : A.IsHermitian) (ar : Commute A R) :
    GroundRelation.density (common R) ∧ forget (common R)=R ∧
    balance A A*common R=0 ∧ common R*balance A A=0 := by
  obtain ⟨p,q⟩ := Remote.common_ok r
  exact ⟨p,q,Tag.stationary a a (sqrt_commutes r.1 ar.symm).symm.eq⟩

theorem conserving (u : Commute A U) : Commute (balance A A) (remote I Uᵀ) :=
  Tag.preserve_charge (Commute.one_right A) u

theorem simultaneous (r : GroundRelation.density R)
    (f : ∀ i, F i ∈ unitary (Operator I)) :
    (∃ Z : G → Operator I, (∀ i, Z i ∈ unitary (Operator I)) ∧
      ∀ i, visible (F i) (Z i) (common R)) ↔ ∀ i, Commute (F i) R := by
  constructor
  · rintro ⟨Y,y,h⟩ i
    have t := Remote.common_ok r
    have m := preserves t.1.1.isHermitian (f i) (y i) (force t.1.1.nonneg (f i) (y i) (h i))
    rwa [t.2] at m
  exact fun h => ⟨fun i => (F i)ᵀ,fun i => transposed (f i),
    fun i => visible_of (transport r.1 (h i))⟩

end ClockFlow.MirrorOrder
