import SplitFlatPairBase

/-! # The flat curvature contraction for a transverse traceless deformation -/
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

/-- First-kind symbols at the flat metric. -/
def christ (a : Vec ℝ) (l i j : I) :=
  (1/2:ℝ) * (a i * pol l j + a j * pol l i - a l * pol i j)

/-- The two gradient arrays correspond to the two different radii. -/
def dChrist (a b : Vec ℝ) (c : Tensor ℝ) (r k i j : I) :=
  christ (c r) k i j - ∑ l, a r * pol k l * christ b l i j

def diagonal (a b : Vec ℝ) (c : Tensor ℝ) (i : I) :=
  ∑ k, (dChrist a b c k k i i + (∑ l, christ a l k l) * christ b k i i -
    (∑ l, christ a k i l * christ b l k i) - dChrist a b c i k i k)

/-- No equality between the two gradients or symmetry of the second
differences is needed. All transverse gradient cross terms cancel. -/
theorem flat_contraction (a b : Vec ℝ) (c : Tensor ℝ) :
    -(∑ i, diagonal a b c i) = c 2 2 - c 1 1 - (3/2:ℝ) * a 0 * b 0 := by
  simp +decide [diagonal,dChrist,christ,pol,Fin.sum_univ_three]
  ring

#print axioms christ
#print axioms dChrist
#print axioms diagonal
#print axioms flat_contraction
end ADM.Split.FlatPair
