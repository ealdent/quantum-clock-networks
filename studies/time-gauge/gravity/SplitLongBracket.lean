import SplitLongBracketBase
import SplitAxialLie

/-! # Longitudinal deformation bracket at arbitrary flat momentum -/
noncomputable section
namespace ADM.Split.AxialLie
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
open Dispersion (Axial Nonalias cosMode sinMode cosProfile)
open NodeShift (spatial DS)
open Three.BetaTest (movedSite)
variable {n : ℕ} {z : Raw n} {u v : R}

def response (U V : Cell n → ℝ) (x : Cell n) :=
  U x * gridDiff n 0 r1 ((2:ℝ) • gridDiff n 0 r1 V) (movedSite x) +
    2 * gridDiff n 0 r1 U x * (2 * gridDiff n 0 r1 V (movedSite x))

theorem contraction (hz : AxialData.Flat z) (hu : Axial (sample n u))
    (V : Cell n → ℝ) :
    sweep z (spatial (long u)) ((2:ℝ) • gridDiff n 0 r1 V) =
      mean n (fun x => momentumAt z x 0 0 * response (sample n u) V x) := by
  have h := (qVelocity (spatial (long u)) z ((2:ℝ) • gridDiff n 0 r1 V)).unique
    (metric hz hu _)
  simpa only [sweep,response,Pi.smul_apply,smul_eq_mul] using h

theorem bracket (hz : AxialData.Flat z) (hu : Axial (sample n u)) (hv : Axial (sample n v)) :
    poisson ((spatial (long u)).grid n) ((spatial (long v)).grid n) z =
      mean n (fun x => momentumAt z x 0 0 *
        (response (sample n u) (sample n v) x - response (sample n v) (sample n u) x)) := by
  rw [poisson_sweep (g:=(2:ℝ) • gridDiff n 0 r1 (sample n u))
    (h:=(2:ℝ) • gridDiff n 0 r1 (sample n v)) (momentum hz hu) (momentum hz hv),
    contraction hz hu,contraction hz hv,←map_sub]
  exact congrArg (mean n) (funext fun x => (mul_sub _ _ _).symm)

#print axioms contraction
#print axioms bracket

end ADM.Split.AxialLie
