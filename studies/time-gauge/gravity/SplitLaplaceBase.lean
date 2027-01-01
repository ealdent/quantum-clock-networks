import SplitDispersionBase
import SplitGravity

/-! # Nearest neighbors for the pure second derivatives of the split ADM normal -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair Dispersion
variable {n : ℕ}

/-- Compose opposite one-sided derivatives in pure directions only. -/
def secondEdge (a b : I) : Tensor E :=
  if a = b then symField (fun p => .step (.edge a false) (.step (.edge a true) p)) false
  else ddq a b

def normalEdge (f : R) : E := .mul (.coeff f) (.add kinetic (potentialWith secondEdge))

def CE (f : R) : SplitLimit.Tree Slot := .leaf (normalEdge f)

theorem edge_one : normalEdge 1 = normalWith secondEdge := rfl
theorem edge_mixed {a b : I} (h : a ≠ b) : secondEdge a b = ddq a b := if_neg h
theorem edge_same (a : I) :
    secondEdge a a =
      symField (fun p => .step (.edge a false) (.step (.edge a true) p)) false := if_pos rfl

#print axioms edge_one
#print axioms edge_mixed
#print axioms edge_same

end ADM.Split.Laplace
