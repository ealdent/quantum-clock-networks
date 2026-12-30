import DeSitterBurstLimits
import DeSitterBurstMinimal
import DeSitterBurstOrder

/-! # A transition vector for the full lattice of distinct-ray resonances

This file takes the frequency estimate as input. It does not assert it for
an instantaneous cubic vertex. See DeSitterBurst.md for the analytic scope. -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Burst


/-- Switched data with an inverse fourth-power estimate have a unique
minimum-norm realization, transported exactly under the free propagator. -/
theorem realization (e : Catalog) (c s t : ℝ) (B : Ordered e → ℂ) (C : ℝ)
    (hb : ∀ g, ‖B g‖ ≤ C / (sumK g.val)^4) :
    HasSum (term e c t B) (synth e c t B) ∧
    Reads e c t B (synth e c t B) ∧
    ‖synth e c t B‖^2 = 2 * ∑' g, ‖B g‖^2 ∧
    evolution e c s t (synth e c s B) = synth e c t B ∧
    ∀ x : fixed e, Reads e c t B x → ‖x‖^2 ≤ ‖synth e c t B‖^2 → x = synth e c t B := by
  have h := summable e B C hb
  refine ⟨hasSum e c t B h,reads e c t B h,norm_sq e c t B h,evolves e c s t B h,?_⟩
  intro x hx
  rw [norm_sq e c t B h]
  exact (minimum e c t B hx).mp

#print axioms realization
#print axioms synth_tendsto_decay
#print axioms reordered_pair
#print axioms tail_sq

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus
