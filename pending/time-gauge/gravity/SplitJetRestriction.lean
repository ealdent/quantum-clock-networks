import SplitJetDefect

/-! # Differentiating the shift on the grid restricts the allowed continuum jets -/
noncomputable section
namespace ADM.Split.JetDefect
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Three Three.BetaTest
variable {n : ℕ} {z : Raw n} {X : Vec R} {i a : I}

open NodeJet

def liftShift (n : ℕ) (X : Vec R) : Vec R :=
  realize (fun a => sample n (X a))
    (fun a i => gridDiff n i r1 (sample n (X a)))

theorem restriction (n : ℕ) (X : Vec R) (z : Raw n) :
    (grid n (NodeShift.spatial X)).eval z = (grid n (SplitADM.shift (liftShift n X))).eval z := by
  rw [read_grid,read_grid]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  simp only [SplitADM.shift,NodeShift.spatial,pairE,read_total,read_mul,read_add,value,
    liftShift,realize_value,realize_derivative,read_diff]
  rfl

theorem weaker (h : Enforces z) (X : Vec R) :
    (grid n (NodeShift.spatial X)).eval z = 0 := by
  rw [restriction]
  exact h _

theorem nodal_spike (z : Raw n) (x : Cell n) (a i : I) :
    (grid n (NodeShift.spatial (spike x a i))).eval z = 0 := by
  simp only [read_grid, NodeShift.spatial,pairE,read_total,read_mul,read_add,read_diff,value,
    spike_value,sub_zero,zero_mul,mul_zero,add_zero,sum_const_zero]

#print axioms restriction
#print axioms weaker
#print axioms nodal_spike

end ADM.Split.JetDefect
