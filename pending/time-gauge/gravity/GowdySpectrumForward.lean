import GowdySpectrumBound
import GowdySpectrumExtension

/-!
# Forward change of the physical mean

For any positive areas in increasing order we now have a semibounded
self-adjoint realization extending the full closed operator, with an
explicit variational domain.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

open Friedrichs
variable {A : Prescription} {s a t : ℝ}

def Forward.data (h : Forward A) : Data A.metricMean (edge A) :=
  ⟨A.metric_dense,A.metric_symmetric,metric_lower h⟩

def friedrichs (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t) :
    LinearPMap ℂ (↥fixed) (↥fixed) :=
  (forward hs ha ht hat).data.op

theorem friedrichs_selfAdjoint (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t) :
    IsSelfAdjoint (friedrichs hs ha ht hat) :=
  (forward hs ha ht hat).data.op_selfAdjoint

theorem friedrichs_extends (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t) :
    (accumulated hs ha ht).metricMean ≤ friedrichs hs ha ht hat :=
  (forward hs ha ht hat).data.extends_operator

theorem friedrichs_bound (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t)
    (x : (friedrichs hs ha ht hat).domain) :
    edge (accumulated hs ha ht) * ‖x.val‖^2 ≤ (⟪x.val,friedrichs hs ha ht hat x⟫_ℂ).re :=
  (forward hs ha ht hat).data.op_lower x

theorem friedrichs_graph (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (hat : a < t)
    (x y : fixed) :
    let h := (forward hs ha ht hat).data
    (x,y) ∈ (friedrichs hs ha ht hat).graph ↔ ∃ u : h.Space, h.incl u = x ∧
      ∀ v : h.Space, ⟪v,u⟫_ℂ =
        ⟪h.incl v,y + c (edge (accumulated hs ha ht)) • x⟫_ℂ :=
  (forward hs ha ht hat).data.form_graph x y

#print axioms friedrichs_selfAdjoint
#print axioms friedrichs_extends
#print axioms friedrichs_bound
#print axioms friedrichs_graph
end ADM.Gowdy.Operator.Spectrum
