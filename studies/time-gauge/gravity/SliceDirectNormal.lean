import SliceDirectBase
import SliceShift

/-! # Bounded normal components on each good marked surface -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Direct
open Family MeasureTheory Pair
open scoped BoundedContinuousFunction Classical

variable {b : Bundle} {S : Finset X} {T : ℝ → Surface → ℂ}
 {N M : X → ℝ} {B C : X → X} {a h : ℝ} {x : X} {A : Surface}


/-- Components are used only at the marked labels of an admitted surface.
The zero extension agrees with the extension of the generators. -/
def nAt (b : Bundle) (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) (a : ℝ) : ℝ :=
  if Good b.patch S A ∧ x ∈ S then component i ((b.F a).n (jet A x)) else 0

theorem nAt_cont (b : Bundle) (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) :
    ContinuousOn (nAt b S A x i) b.K := by
  unfold nAt
  by_cases ha : Good b.patch S A ∧ x ∈ S
  · simp only [if_pos ha]
    have h : ContinuousOn (fun a => (a,jet A x)) b.K :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact (component i).continuous.comp_continuousOn
      (b.smooth.continuousOn.comp h (fun a h => ha.1.mem ha.2 a h))
  simp only [if_neg ha,continuousOn_const]

theorem nAt_bound (b : Bundle) (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) :
    ∃ C : ℝ, ∀ r, |nAt b S A x i (b.p r)| ≤ C := by
  obtain ⟨C,hC⟩ := b.compact.exists_bound_of_continuousOn (nAt_cont b S A x i)
  exact ⟨C,fun r => hC _ (b.inside r)⟩

def normal (b : Bundle) (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) : Op Shift.H :=
  Shift.meter (fun r => nAt b S A x i (b.p r))
    ((nAt_cont b S A x i).comp_continuous b.hp b.inside) (nAt_bound b S A x i)

theorem normal_ae (b : Bundle) (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) (ψ : Shift.H) :
    ⇑(normal b S A x i ψ) =ᵐ[volume] fun r => (nAt b S A x i (b.p r) : ℂ) * ψ r :=
  Shift.meter_ae _ _ _ ψ

theorem normal_self (b : Bundle) (S : Finset X) (A : Surface) (x : X) (i : TiltIndex) :
    IsSelfAdjoint (normal b S A x i) := Shift.meter_selfAdjoint _ _ _
#print axioms nAt_cont
#print axioms nAt_bound
#print axioms normal_ae
#print axioms normal_self

end Direct

end ADM.Slice
