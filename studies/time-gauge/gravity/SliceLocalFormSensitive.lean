import SliceLocalFormTimes
import SliceReductionPersist

/-! # Find a fixed sensitive input in any dense domain -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace LocalForm
open scoped InnerProduct Real
open ContinuousLinearMap Pair LocalAction.Torus
variable {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {J : E →ₗᵢ[ℂ] F} {T : X → (F →ₗᵢ[ℂ] F)}
open Reduction TopologicalSpace
variable {S : Set ℝ} {r : ℝ} {U : Set E}
variable {u v : E} {w : X → F} {b : F} {L d c ε η K : ℝ}
variable {G : ℝ → Op E} {W : ℝ → ℝ → X → E → F}

/-- At a responsive epoch some member of any dense input set gives the
strict scalar lower bound. The input can depend on the epoch. -/
theorem sensitive_exists
    (hU : Dense U) (ha : ∀ t, IsSelfAdjoint (G t))
    {V : Op E} (hd : HasDerivAt G V r) (hv : IsSelfAdjoint V)
    (hc : 0 ≤ c) (hs : c < ‖G r * V - V * G r‖) :
    ∃ v ∈ U, sensitive G (c * ‖v‖^2) v r := by
  obtain ⟨z,hz,he⟩ := unit_test (ha r) hv hc hs
  have ho : IsOpen {v : E | c * ‖v‖^2 < ‖⟪v,(G r * V - V * G r) v⟫_ℂ‖} :=
    isOpen_lt (by fun_prop : Continuous (fun v : E => c * ‖v‖^2))
      ((continuous_id.inner (𝕜:=ℂ) (G r * V - V * G r).continuous).norm)
  obtain ⟨v,hv',hm⟩ := hU.exists_mem_open ho ⟨z,by simpa [hz] using he⟩
  refine ⟨v,hv',?_⟩
  filter_upwards [test_persists (v:=v) (R:=c*‖v‖^2) (G r) hd hm] with t ht
  rwa [comm_form (ha r) (ha t)] at ht
#print axioms sensitive_exists

end LocalForm

end ADM.Slice
