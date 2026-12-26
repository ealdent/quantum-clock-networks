import ClockFlow.LinearOptions
import ClockFlow.ControlRange

/-! Options inside the two linear commutants have the same connectedness
as operations constrained just by charges. -/
noncomputable section
namespace ClockFlow.Conserving
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {U V A B X Y Q : Operator I} {K L : Type*} {D : K → Operator I} {H : L → Operator I}

def constraints (D : K → Operator I) (H : L → Operator I) :
    ↥(tests D H) → Operator I := fun c => c.1

theorem both [Nonempty I] :
    allowed (constraints D H) U ↔ allowed H U ∧ selectable D (channel U) := by
  rw [option_iff]
  exact and_congr_right fun _ =>
    ⟨fun a _ h => a ⟨_,h⟩,fun a c => central_iff.mp a _ c.2⟩

theorem always_idle [Nonempty I] (D : K → Operator I) (H : L → Operator I) :
    allowed H 1 ∧ selectable D (channel 1) := both.mp (idle _)

theorem range_test [Nonempty I] (a : allowed H U ∧ selectable D (channel U))
    (b : allowed H V ∧ selectable D (channel V))
    {r : Operator I → ℝ} (h : Continuous r) {y : ℝ} (l : r U ≤ y) (t : y ≤ r V) :
    ∃ W, allowed H W ∧ selectable D (channel W) ∧ r W=y := by
  obtain ⟨_,w,p⟩ := response (both.mpr a) (both.mpr b) h l t
  exact ⟨_,(both.mp w).1,(both.mp w).2,p⟩

end ClockFlow.Conserving
