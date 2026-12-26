import ClockFlow.OrbitRecord

/-! An untried input has a unique answer exactly when it commutes
with the residual symmetry space. In all other feasible cases even
a countable list cannot contain all answers. -/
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

def forecasts (D : K → Operator I) (H : L → Operator I)
    (f g : P → Operator I) (A : Operator I) :=
  {B | ∃ U, table D H f g U ∧ channel U A=B}

def predictable (D : K → Operator I) (H : L → Operator I)
    (f : P → Operator I) (A : Operator I) :=
  A ∈ central (symmetries (recorded D H f) : Set (Operator I))

theorem predictive_iff : predictable D H f A ↔
    ∀ V, allowed (recorded D H f) V → channel V A=A := by
  change (∀ Z ∈ symmetries (recorded D H f), Commute A Z) ↔ _
  rw [← commutes_all]
  exact forall_congr' fun _ => forall_congr' fun v => (fixed v.1).symm

theorem same_forecast (p : predictable D H f A) (g : P → Operator I) :
    (forecasts D H f g A).Subsingleton := by
  rintro _ ⟨U,a,rfl⟩ _ ⟨V,b,rfl⟩
  obtain ⟨R,r,rfl⟩ := a.coset.mp b
  rw [compose,predictive_iff.mp p R r]

omit [DecidableEq I] in
theorem continuous_forecast (U A : Operator I) :
    Continuous (fun W => channel (U*W) A) := by
  have t : Continuous (fun W => U*W) := continuous_const.mul continuous_id
  exact (t.mul continuous_const).mul t.star

theorem forecast_count (a : table D H f g U) :
    (forecasts D H f g A).Countable ↔ predictable D H f A := by
  refine ⟨?_,fun h => (same_forecast h g).countable⟩
  intro c
  apply predictive_iff.mpr
  intro V v
  have k : channel (U*V) A=channel (U*1) A :=
    countable_values v (idle _) (continuous_forecast U A) c
      (fun _ w => ⟨_,a.more w,rfl⟩)
  rw [Matrix.mul_one,compose] at k
  have t := congrArg (channel Uᴴ) k
  rwa [channel_cancel a.1.1,channel_cancel a.1.1] at t

theorem forecast_test (a : table D H f g U) :
    (forecasts D H f g A).Subsingleton ↔ predictable D H f A :=
  ⟨fun h => (forecast_count a).mp h.countable,fun h => same_forecast h g⟩

end ClockFlow.Conserving
