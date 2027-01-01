import ClockFlow.OrbitPredict

/-! Uniqueness as a channel amounts to forecasting every input.
Any genuine freedom gives uncountably many different channels. -/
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

def devices (D : K → Operator I) (H : L → Operator I) (f g : P → Operator I) :=
  {F | ∃ U, table D H f g U ∧ channel U=F}

def onlyScalars (S : Set (Operator I)) := ∀ X ∈ S, ∀ A, Commute X A

theorem scalar_iff : onlyScalars S ↔ ∀ X ∈ S, ∃ c : ℂ, X = c • (1:Operator I) := by
  constructor
  · intro h X x
    obtain ⟨z,t⟩ := mem_range_scalar_of_commute_single (M:=X)
      (fun _ _ _ => (h X x _).symm)
    refine ⟨z,?_⟩
    rw [← t,scalar_apply,smul_eq_diagonal_mul,Matrix.mul_one]
  intro h X x A
  obtain ⟨z,rfl⟩ := h X x
  exact (Commute.one_left A).smul_left z

theorem no_freedom :
    onlyScalars (symmetries (recorded D H f) : Set (Operator I)) ↔ ∀ A, predictable D H f A :=
  ⟨fun h _ _ a => (h _ a _).symm,fun h _ a A => (central_iff.mp (h A) _ a).symm⟩

theorem device_unique (p : onlyScalars (symmetries (recorded D H f) : Set (Operator I)))
    (g : P → Operator I) : (devices D H f g).Subsingleton := by
  rintro _ ⟨U,a,rfl⟩ _ ⟨V,b,rfl⟩
  funext X
  exact same_forecast (no_freedom.mp p X) g ⟨_,a,rfl⟩ ⟨_,b,rfl⟩

theorem device_count (a : table D H f g U) :
    (devices D H f g).Countable ↔ onlyScalars (symmetries (recorded D H f) : Set (Operator I)) := by
  refine ⟨?_,fun p => (device_unique p g).countable⟩
  intro k
  apply no_freedom.mpr
  intro A
  apply (forecast_count a).mp
  apply (k.image (fun F => F A)).mono
  rintro _ ⟨V,b,rfl⟩
  exact ⟨_,⟨_,b,rfl⟩,rfl⟩

theorem device_test (a : table D H f g U) :
    (devices D H f g).Subsingleton ↔ onlyScalars (symmetries (recorded D H f) : Set (Operator I)) :=
  ⟨fun h => (device_count a).mp h.countable,fun p => device_unique p g⟩

end ClockFlow.Conserving
