import SplitAxialDataRead
import SplitAxialShiftPairing

/-! # At the identity metric the nodal spatial constraint is minus twice the divergence -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

/-- Centered divergence of the projected lattice momentum. -/
def divergence (z : Raw n) (k : I) : Cell n → ℝ :=
  ∑ i, gridDiff n i r1 (fun x => momentumAt z x i k)

namespace Flat
variable {z : Raw n} (hz : Flat z)
include hz

private theorem shifted_metric (x : Cell n) (i j : I) :
    read z x (moved i j) = delta i j := by
  unfold Flat at hz
  simp only [moved, symField, read_mul, read_half, read_add, read_move, read_letter, hz,
    delta_sym j i]
  ring

private theorem shifted_derivative (x : Cell n) (k i j : I) :
    read z x (movedD k i j) = 0 := by
  unfold Flat at hz
  simp only [movedD, symField, read_mul, read_add, read_move, read_diff, read_letter, hz,
    sub_self, mul_zero, add_zero]

private theorem contract (i j k l : I) :
    (fun x => momentumAt z x i j) * (fun x => read z x (moved k l)) =
      if k = l then (fun x => momentumAt z x i j) else 0 := by
  funext x
  by_cases h : k = l <;> simp [hz.shifted_metric, delta, h]

theorem density (k : I) : spatialDensity z k = (-2 : ℝ) • divergence z k := by
  have hd (a i j : I) : (fun x => read z x (movedD a i j)) = 0 :=
    funext fun x => hz.shifted_derivative x a i j
  have hs (j : I) : (fun x => momentumAt z x k j) = (fun x => momentumAt z x j k) := by
    funext x
    simp only [momentumAt]
    rw [add_comm]
  simp only [spatialDensity, spatialTerm, hd, mul_zero, hz.contract,
    apply_ite (gridDiff n _ r1), map_zero,
    sum_sub_distrib, sum_const_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [sum_comm (f := fun i j => if i = k then
    gridDiff n j r1 (fun x => momentumAt z x i j) else 0)]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, hs, divergence, neg_smul, two_smul]
  abel

theorem spatial (X : Vec R) :
    (grid n (NodeShift.spatial X)).eval z =
      -2 * ∑ k, mean n (divergence z k * sample n (X k)) := by
  rw [spatial_pairing, Finset.mul_sum]
  simp only [hz.density, smul_mul_assoc, map_smul, smul_eq_mul]

theorem spatial_zero (h : ∀ k, divergence z k = 0) (X : Vec R) :
    (grid n (NodeShift.spatial X)).eval z = 0 := by
  simp only [hz.spatial X, h, zero_mul, map_zero, sum_const_zero, mul_zero]

end Flat

#print axioms divergence
#print axioms Flat.density
#print axioms Flat.spatial
#print axioms Flat.spatial_zero

end ADM.Split.AxialData
