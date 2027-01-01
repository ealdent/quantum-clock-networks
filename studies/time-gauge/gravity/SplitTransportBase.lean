import SplitAxialDataRead
import SplitThreeKinetic

/-! A linear lattice stencil paired with momentum, and its adjoint momentum direction. -/
noncomputable section
namespace ADM.Split.Transport
open SplitLimit TorusSpace Finset SplitADM Repeat
open Three (metricAt)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

abbrev Stencil (n : ℕ) := Module.End ℝ (Cell n → ℝ)

def generator (L : Stencil n) (z : Raw n) : ℝ :=
  mean n (fun x => ∑ i, ∑ j, momentumAt z x i j * L (fun y => metricAt z y i j) x)

def drift (B : Stencil n) (z : Raw n) : Raw n := fun a =>
  if a.2.2 then B (fun y => momentumAt z y a.2.1.1 a.2.1.2) a.1 else 0

theorem drift_metric (B : Stencil n) (z : Raw n) (x : Cell n) (a : Slot) :
    drift B z (x,a,false) = 0 := rfl

theorem drift_momentum (B : Stencil n) (z : Raw n) (x : Cell n) (a : Slot) :
    drift B z (x,a,true) = B (fun y => momentumAt z y a.1 a.2) x := rfl

#print axioms Stencil
#print axioms generator
#print axioms drift
#print axioms drift_metric
#print axioms drift_momentum
end ADM.Split.Transport
