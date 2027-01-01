import ClockFlow.OrbitFaithful
import Mathlib.Analysis.Matrix.Order

/-! The square root of a positive matrix preserves every commutant.
The positive factor can therefore be removed inside the algebra. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}
variable {S T : Set (Operator I)} {E F W R : Operator I}
open scoped ComplexOrder
variable {J : Type*} [Fintype J] [DecidableEq J] {M N : Matrix I J ℂ}
open scoped MatrixOrder

theorem sqrt_commutes (p : A.PosSemidef) (h : Commute A Q) : Commute (CFC.sqrt A) Q := by
  have a : IsSelfAdjoint A := p.isHermitian
  rw [CFC.sqrt_eq_cfc,cfc_nnreal_eq_real _ A p.nonneg,cfc_real_eq_complex _ a]
  exact normal_commutes a.isStarNormal h (by rw [p.isHermitian.eq]; exact h) _

theorem sqrt_here (p : A.PosSemidef) (a : A ∈ central S) : CFC.sqrt A ∈ central S :=
  fun _ h => sqrt_commutes p (a _ h)

theorem square_root (A : Operator I) :
    (CFC.sqrt (Aᴴ*A)).IsHermitian ∧
    CFC.sqrt (Aᴴ*A) * CFC.sqrt (Aᴴ*A) = Aᴴ*A := by
  have p := posSemidef_conjTranspose_mul_self A
  exact ⟨IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _),CFC.sqrt_mul_sqrt_self _ p.nonneg⟩

theorem undo_root (u : IsUnit X) :
    ∃ B : Operator I, B * CFC.sqrt (Xᴴ*X) = 1 ∧ CFC.sqrt (Xᴴ*X) * B = 1 ∧
      ∀ Q, Commute (Xᴴ*X) Q → Commute B Q := by
  have p := posSemidef_conjTranspose_mul_self X
  have k : IsUnit (CFC.sqrt (Xᴴ*X)) :=
    (CFC.isUnit_sqrt_iff _ p.nonneg).mpr (u.star.mul u)
  refine ⟨↑k.unit⁻¹,by simpa only [k.unit_spec] using k.unit.inv_mul,
    by simpa only [k.unit_spec] using k.unit.mul_inv,?_⟩
  intro Q q
  apply Commute.units_inv_left
  rw [k.unit_spec]
  exact sqrt_commutes p q

end ClockFlow.Conserving
