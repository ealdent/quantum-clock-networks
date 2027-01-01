import SplitAxialEvenRead

/-! # Adjoint directed evaluations at constant longitudinal momentum -/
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
open EvenNode (directed movedBy movedDBy backward blend)
open ShiftFlow (strain vary)
variable {n : ℕ} {z : Raw n} {u v : R} {c : ℝ}

private theorem shift_commutes (U : Cell n → ℝ) (k : Offset) :
    gridDiff n 0 r1 (SplitLimit.shift n k U) = SplitLimit.shift n k (gridDiff n 0 r1 U) := by
  funext x
  change FlatPair.difference r1 0 (SplitLimit.shift n k U) x =
    FlatPair.difference r1 0 U (x + rot n k)
  simp only [FlatPair.difference, SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_right_comm x _ (rot n k), add_right_comm x _ (rot n k)]

theorem directed_vary (hp : ∀ x, momentumAt z x 0 0 = c)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) (o : Near) :
    (directed o (long u)).grid n (vary z (long v)) =
      2 * c * mean n (gridDiff n 0 r1 (sample n u) *
        SplitLimit.shift n (o.steps n) (gridDiff n 0 r1 (sample n v))) := by
  let U := sample n u
  let W := SplitLimit.shift n (o.steps n) (gridDiff n 0 r1 (sample n v))
  have h :
      (fun x => read (vary z (long v)) x (directed o (long u))) =
        c • ((2 : ℝ) • (U * gridDiff n 0 r1 W) + (4 : ℝ) • (gridDiff n 0 r1 U * W)) := by
    unfold W
    rw [shift_commutes]
    funext x
    simp only [directed_vary_read z o hu hv, hp, U, map_smul, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, smul_eq_mul, SplitLimit.shift, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  change mean n (fun x => read (vary z (long v)) x (directed o (long u))) =
    2 * c * mean n (gridDiff n 0 r1 U * W)
  rw [h, map_smul, map_add, map_smul, map_smul, mean_gridDiff]
  simp only [smul_eq_mul]
  ring

theorem backward_vary (hp : ∀ x, momentumAt z x 0 0 = c)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) :
    (directed backward (long u)).grid n (vary z (long v)) =
      (directed eight (long v)).grid n (vary z (long u)) := by
  rw [directed_vary hp hu hv, directed_vary hp hv hu,
    mean_shift n (eight.steps n), mul_comm (SplitLimit.shift n (-(eight.steps n)) _)]
  rfl

theorem forward_gap (hz : AxialData.Flat z) (hp : ∀ x, momentumAt z x 0 0 = c)
    (hu : Axial (sample n u)) (hv : Axial (sample n v)) :
    (directed eight (long u)).grid n (vary z (long v)) -
      (directed eight (long v)).grid n (vary z (long u)) =
        poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z := by
  rw [directed_vary hp hu hv, directed_vary hp hv hu,
    bracket_pairing hz hp hu hv, mean_shift n (eight.steps n),
    mul_comm (SplitLimit.shift n (-(eight.steps n)) _)]
  simp only [skewEight, map_sub, shift_commutes, mul_sub]

#print axioms directed_vary
#print axioms backward_vary
#print axioms forward_gap

end ADM.Split.AxialLie
