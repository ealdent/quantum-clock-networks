import ClockFlow.LinearCentral

/-! Every linear identity on the unitaries in a commutant
extends to the whole commutant if the constraints include adjoints. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}

variable {S : Set (Operator I)} {P : Submodule ℂ (Operator I)}

theorem hermitian_span (s : selfClosed S) (k : ∀ U, U ∈ unitary (Operator I) →
    U ∈ central S → U ∈ P) (a : A.IsHermitian) (h : A ∈ central S) : A ∈ P := by
  obtain ⟨U,r,u,e,c⟩ := from_hermitian a
  have q : U ∈ central S := fun X x => c _ (central_iff.mp h X x)
  have z : Uᴴ ∈ unitary (Operator I) := (unitary.mem_iff.mpr
    (by change star (star U) * star U=1 ∧ star U * star (star U)=1
        rw [star_star]; exact ⟨after u,before u⟩))
  rw [e]
  exact P.smul_mem r (P.add_mem (k U u q) (k Uᴴ z (s.central _ q)))

omit [Fintype I] [DecidableEq I] in
theorem cartesian (X : Operator I) :
    (X+Xᴴ).IsHermitian ∧ (Complex.I • (X-Xᴴ)).IsHermitian ∧
    X=(1/2:ℂ) • ((X+Xᴴ)-Complex.I • (Complex.I • (X-Xᴴ))) := by
  constructor
  · rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  constructor
  · rw [IsHermitian,conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
      ← starRingEnd_apply,Complex.conj_I]
    module
  rw [smul_smul,← sq,Complex.I_sq]
  module

theorem span_test (s : selfClosed S) :
    (∀ U, U ∈ unitary (Operator I) → U ∈ central S → U ∈ P) ↔ central S ≤ P := by
  constructor
  · intro k X h
    obtain ⟨a,b,d⟩ := cartesian X
    have m : Xᴴ ∈ central S := s.central X h
    have p := hermitian_span s k a ((central S).add_mem h m)
    have q := hermitian_span s k b
      ((central S).smul_mem _ ((central S).sub_mem h m))
    rw [d]
    exact P.smul_mem _ (P.sub_mem p (P.smul_mem _ q))
  exact fun k _ _ v => k v

theorem linear_test (s : selfClosed S) :
    (∃ U, U ∈ unitary (Operator I) ∧ U ∈ central S ∧ U ∉ P) ↔
      ∃ X, X ∈ central S ∧ X ∉ P := by
  apply not_iff_not.mp
  push Not
  exact span_test s

end ClockFlow.Conserving
