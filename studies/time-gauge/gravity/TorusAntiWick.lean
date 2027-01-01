import TorusAntiWickCylinder
import TorusAntiWickStrong
import TorusAntiWickCompression

/-! # Positive anti-Wick quantization on the complete neutral torus space -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open Bargmann (coherentCoeff mono weight weight_pos)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 900000

open ProbabilityTheory

/-- The constant symbol gives exactly the identity, also after charge reduction. -/
theorem physical_one :
    physical (fun _ => 1) measurable_const (C:=1) (fun _ => by simp) (fun _ _ _ => rfl) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [physical_apply,operator_one]
  rfl

#print axioms physical_one
#print axioms physical_norm
#print axioms physical_tendsto
#print axioms physical_strong_derivative
#print axioms cylinder_compare

end ADM.Quantum.AntiWick.Infinite
