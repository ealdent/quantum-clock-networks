import SplitEvenNodeBase
import SplitAxialDataRead

/-! Symmetric derivatives of sampled shifts and their lattice configurations. -/
noncomputable section
namespace ADM.Split.ShiftFlow
open SplitLimit TorusSpace Finset SplitADM Repeat EvenNode
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {z : Raw n}

def strain (n : ℕ) (X : Vec R) (i j : I) : Cell n → ℝ :=
  gridDiff n i r1 (sample n (X j)) + gridDiff n j r1 (sample n (X i))

def vary (z : Raw n) (X : Vec R) : Raw n := fun b =>
  if b.2.2 then z b else strain n X b.2.1.1 b.2.1.2 b.1

theorem strain_sym (n : ℕ) (X : Vec R) (i j : I) :
    strain n X i j = strain n X j i := add_comm _ _

theorem vary_metric (z : Raw n) (X : Vec R) (x : Cell n) (i j : I) :
    vary z X (x,(i,j),false) = strain n X i j x := rfl

theorem vary_momentum (z : Raw n) (X : Vec R) (x : Cell n) :
    momentumAt (vary z X) x = momentumAt z x := rfl

#print axioms strain
#print axioms vary
#print axioms strain_sym
#print axioms vary_metric
#print axioms vary_momentum

end ADM.Split.ShiftFlow
