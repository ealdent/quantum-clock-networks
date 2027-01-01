import SplitSemiTest
import SplitSemiMass

/-! # Ordered products of displaced lattice Lie trees -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM (Slot)
open Repeat (End Fock)
open Moment (CellPoly)
variable {n : ℕ}

/-- Product in the input order. Every bracket uses the same parameter d². -/
def raw (w : List (SplitLimit.Tree Slot)) (d : ℝ) (x : Config n Slot) : End :=
  (w.map fun t => tree (fun _ : Unit => d^2) (fun _ => displaced (Fock n) x d) t ()).prod

def predicted (w : List (SplitLimit.Tree Slot)) (x : Config n Slot) : ℝ :=
  (w.map fun t => t.grid n x).prod

#print axioms raw
#print axioms predicted
end ADM.Split.Semi
