import SplitRepeatShift
import SplitCost

/-! # Two transverse traceless metric perturbations of a flat lattice -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat
variable {n : ℕ}

def pol (i j : I) : ℝ :=
  if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then -1 else 0

def pulse (x : Cell n) : Raw n :=
  fun a => if a.1 = x ∧ a.2.2 = false then pol a.2.1.1 a.2.1.2 else 0

def jump (x : Cell n) : Cell n :=
  x + rot n (fun i => if i = 0 then 3 else 0)

#print axioms pol
#print axioms pulse
#print axioms jump
end ADM.Split.FlatPair
