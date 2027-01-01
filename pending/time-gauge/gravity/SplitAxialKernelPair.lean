import SplitLongBracket

/-! # Pairing formula for the actual longitudinal Poisson matrix -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit TorusSpace Finset SplitADM Repeat
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open Dispersion (Axial)
open NodeShift (spatial)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R} {c : ℝ}

/-- Difference of the backwards and forwards translations by eight cells. -/
def skewEight (U : Cell n → ℝ) : Cell n → ℝ :=
  SplitLimit.shift n (-(eight.steps n)) U - SplitLimit.shift n (eight.steps n) U

theorem skewEight_axial {U : Cell n → ℝ} (hU : Axial U) : Axial (skewEight U) := by
  intro x y he
  have h (k : Offset) : SplitLimit.shift n k U x = SplitLimit.shift n k U y :=
    hU (x + rot n k) (y + rot n k) (by simp [he])
  simp only [skewEight, Pi.sub_apply, h]

theorem skewEight_parts (U V : Cell n → ℝ) :
    mean n (U * skewEight V) = -mean n (skewEight U * V) := by
  simp only [skewEight, mul_sub, sub_mul, map_sub, mean_shift, neg_neg]
  ring

private theorem diff_shift (U : Cell n → ℝ) (k : Offset) :
    gridDiff n 0 r1 (SplitLimit.shift n k U) = SplitLimit.shift n k (gridDiff n 0 r1 U) := by
  funext x
  change FlatPair.difference r1 0 (SplitLimit.shift n k U) x =
    FlatPair.difference r1 0 U (x + rot n k)
  simp only [FlatPair.difference, SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_right_comm x _ (rot n k), add_right_comm x _ (rot n k)]

theorem response_mean (U V : Cell n → ℝ) :
    mean n (response U V) =
      2 * mean n (gridDiff n 0 r1 U * SplitLimit.shift n (eight.steps n) (gridDiff n 0 r1 V)) := by
  have he : response U V =
      (2 : ℝ) • (U * gridDiff n 0 r1 (SplitLimit.shift n (eight.steps n) (gridDiff n 0 r1 V))) +
      (4 : ℝ) • (gridDiff n 0 r1 U * SplitLimit.shift n (eight.steps n) (gridDiff n 0 r1 V)) := by
    rw [diff_shift]
    funext x
    simp only [response, map_smul, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk, movedSite]
    ring
  rw [he, map_add, map_smul, map_smul, mean_gridDiff, smul_eq_mul, smul_eq_mul]
  ring

theorem bracket_pairing (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) :
    poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z =
      2 * c * mean n (gridDiff n 0 r1 (sample n v) *
        gridDiff n 0 r1 (skewEight (sample n u))) := by
  rw [bracket hz hu hv]
  simp only [hp]
  change mean n (c • (response (sample n u) (sample n v) -
    response (sample n v) (sample n u))) = _
  rw [map_smul, smul_eq_mul, map_sub, response_mean, response_mean, mean_shift,
    mul_comm (SplitLimit.shift n (-(eight.steps n)) _) (gridDiff n 0 r1 (sample n v))]
  simp only [skewEight, map_sub, diff_shift, mul_sub]
  ring

#print axioms skewEight
#print axioms skewEight_axial
#print axioms skewEight_parts
#print axioms response_mean
#print axioms bracket_pairing

end ADM.Split.AxialLie
