import SplitAxialRateVariation
import SplitAxialRateMean
import SplitNodeShiftBase

/-! # Shift response of the transverse area and its vanishing on axial averages -/
noncomputable section
namespace ADM.Split.AxialData
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ}

private theorem bump_pair (P M : Tensor ℝ) (i : I) (t : ℝ) :
    pair (bumpP P i t) M = pair P M + t * M i i := by
  simp [pair, bumpP, add_mul, ite_and, ite_mul, sum_add_distrib]

namespace Flat
variable {z : Raw n} (hz : Flat z)
include hz

private theorem read_spatial (X : Vec R) (x : Cell n) :
    read z x (NodeShift.spatial X) =
      pair (momentumAt z x) (fun i j =>
        gridDiff n i r1 (sample n (X j)) x + gridDiff n j r1 (sample n (X i)) x) := by
  have hu (i j : I) : read z x (moved i j) = delta i j := by
    unfold Flat at hz
    simp only [moved, symField, read_mul, read_half, read_add, read_move, read_letter, hz,
      delta_sym j i]
    ring
  have hd (k i j : I) : read z x (movedD k i j) = 0 := by
    unfold Flat at hz
    simp only [movedD, symField, read_mul, read_add, read_move, read_diff, read_letter, hz,
      sub_self, mul_zero, add_zero]
  have step (i j : I) : read z x (.step (.diff i r1) (.coeff (X j))) =
      gridDiff n i r1 (sample n (X j)) x := rfl
  simp only [NodeShift.spatial, pairE, read_total, read_mul, read_add, read_p, hu, hd, step,
    mul_zero, zero_add, delta, ite_mul, one_mul, zero_mul, sum_add_distrib,
    sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, pair]

theorem coord_spatial (X : Vec R) (x : Cell n) (i : I) :
    count n * coord ((NodeShift.spatial X).grid n) (x,(i,i),true) z =
      2 * gridDiff n i r1 (sample n (X i)) x := by
  apply coord_of_increment _ _ _ _ _ 0
  intro t y
  rw [(hz.varyP x i t).read_spatial, hz.read_spatial, momentum_varyP]
  by_cases h : y = x
  · subst y
    rw [if_pos rfl, if_pos rfl, bump_pair]
    ring
  rw [if_neg h, if_neg h, add_zero]

theorem area_spatial (X : Vec R) (x : Cell n) :
    poisson (area x) ((NodeShift.spatial X).grid n) z =
      gridDiff n 1 r1 (sample n (X 1)) x + gridDiff n 2 r1 (sample n (X 2)) x := by
  rw [hz.area_poisson, mul_add, hz.coord_spatial, hz.coord_spatial]
  ring

/-- Each transverse average is insensitive to the nodal shift at the flat metric. -/
theorem weightedArea_spatial {w : Cell n → ℝ} (hw : Dispersion.Axial w) (X : Vec R) :
    poisson (weightedArea w) ((NodeShift.spatial X).grid n) z = 0 := by
  rw [hz.weightedArea_poisson]
  simp only [hz.area_spatial]
  change mean n (w * (gridDiff n 1 r1 (sample n (X 1)) +
    gridDiff n 2 r1 (sample n (X 2)))) = 0
  have hd (i : I) (hi : i ≠ 0) : gridDiff n i r1 w = 0 :=
    funext (hw.off r1 hi)
  rw [mul_add, map_add, mean_gridDiff, mean_gridDiff, hd 1 (by decide), hd 2 (by decide),
    zero_mul, zero_mul, map_zero, neg_zero, add_zero]

theorem meanArea_spatial (X : Vec R) :
    poisson meanArea ((NodeShift.spatial X).grid n) z = 0 := by
  have he : (weightedArea (n := n) 1) = meanArea := by
    funext u
    simp [weightedArea, meanArea]
  rw [← he]
  exact hz.weightedArea_spatial (fun _ _ _ => rfl) X

end Flat

#print axioms Flat.coord_spatial
#print axioms Flat.area_spatial
#print axioms Flat.weightedArea_spatial
#print axioms Flat.meanArea_spatial

end ADM.Split.AxialData
