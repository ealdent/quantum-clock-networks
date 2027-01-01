import GowdyArealSwitchState
import GowdyArealSwitchInvariant
import GowdyArealPrice

/-! # Inverting the calibration of a signed clock -/
noncomputable section
namespace ADM.Gowdy.ArealSwitch
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealCovariant
open Physical (fixed)
open scoped InnerProductSpace
variable (e : Sign)

open ArealPrice
open scoped ENNReal


set_option maxHeartbeats 135000
theorem affine_error (μ : Measure ℝ) (a q δ : ℝ) :
    μ.map (fun u => a + e.val*(q-u)) {b | δ ≤ |reading e a q-b|} =
      μ {u | δ ≤ |u|} := by
  have hm : MeasurableSet {b : ℝ | δ ≤ |reading e a q-b|} :=
    measurableSet_le measurable_const (by fun_prop)
  have hm' : Measurable (fun u : ℝ => a + e.val*(q-u)) := by fun_prop
  refine (Measure.map_apply (μ := μ) hm' hm).trans ?_
  suffices h : (fun u : ℝ => a + e.val*(q-u)) ⁻¹' {b | δ ≤ |reading e a q-b|} =
      {u | δ ≤ |u|} by rw [h]
  ext u
  simp only [Set.mem_preimage,Set.mem_setOf_eq]
  rw [show reading e a q - (a + e.val*(q-u)) = e.val*u by unfold reading;ring,abs_mul]
  rcases cases_sign e with h|h <;> simp [h]

#print axioms affine_error

end ADM.Gowdy.ArealSwitch
