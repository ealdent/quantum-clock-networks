import ClockFlow.OrbitStationary
import ClockFlow.BasisCoexist

/-! A specified charge whose matrix is in the candidate algebra
cannot be distinguished from its own phase symmetries by stationary probes. -/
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
variable {P : Type*} {f g : P → Operator I}
open GroundRelation
variable {e : I → ℝ} {x : I → ℂ} {i j : I}

def energy (e : I → ℝ) : Operator I := diagonal (occupations e)

omit [Fintype I] in
theorem energy_herm (e : I → ℝ) : (energy e).IsHermitian := by
  rw [energy,IsHermitian,diagonal_conjTranspose]
  simp [occupations]

theorem energy_test : Commute (energy e) A ↔ ∀ i j, A i j≠0 → e i=e j := by
  rw [energy,diagonal_test]
  simp [occupations]

theorem stationary_limit {C : Operator I} (h : C.IsHermitian) (s : C ∈ options D H)
    (a : ∀ k, Commute C (f k)) (b : predictable D H f A) : Commute C A := by
  have r : C ∈ symmetries f := by
    rintro _ ⟨k,rfl|rfl⟩
    · exact a k
    exact (adjoint_test (X:=f k) (Y:=C) (by rw [h.eq]; exact (a k).symm)).symm
  exact (central_iff.mp b _ (residual.mpr ⟨s,r⟩)).symm

theorem uncountable_coherence {C : Operator I} (h : C.IsHermitian) (s : C ∈ options D H)
    (a : ∀ k, Commute C (f k)) (b : table D H f g U) (n : ¬ Commute C A) :
    ¬(forecasts D H f g A).Countable :=
  fun w => n (stationary_limit h s a ((forecast_count b).mp w))

end ClockFlow.Conserving
