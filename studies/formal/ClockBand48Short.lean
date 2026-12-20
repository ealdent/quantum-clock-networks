import Formal.ClockBand48Rate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Enclose the drift angle and both square roots in the finite-time certificate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Band48
open Readout Resonance Register Offset Apparatus Grouped

open Real BandClock BandRead BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate
variable {a b c x u v : ℝ} {d r D : ℕ} {k l : Fin r} {z : ℂ}
open QuadraticLadder (radius Freq H bound)
open Horizon (angle margin report detect)
variable {t δ : ℝ}


theorem calibrated (τ : ℝ) :
    angle 48 552000 τ = (τ+π/4)/1000 := by
  norm_num [angle,QuadraticLadder.size,QuadraticLadder.radius,PhaseAccuracy.budget]
  ring

theorem short : angle 48 552000 10 ∈ Set.Icc (0:ℝ) 0.0107854 := by
  rw [calibrated]
  exact ⟨by positivity,by linarith only [pi_lt_d4]⟩

theorem roots :
    0.86031387 ≤ √(BandRead.rate 48 3) ∧ √(1-BandRead.rate 48 3) ≤ 0.50976469 := by
  have a := interval.1
  exact ⟨le_sqrt_of_sq_le (by linarith only [a]), sqrt_le_iff.mpr
    ⟨by norm_num,by linarith only [a]⟩⟩

theorem close (g : δ ∈ Set.Icc (0:ℝ) 0.0107854) :
    0.7306246 ≤ PhaseAccuracy.floorRate δ (BandRead.rate 48 3) ∧ δ^2 ≤ 0.000116325 := by
  have h := pow_le_pow_left₀ g.1 g.2 2
  have a : 1-(0.0107854:ℝ)^2/2 ≤ cos δ :=
    le_trans (by linarith only [h]) one_sub_sq_div_two_le_cos
  have b := mul_le_mul roots.1 a (by norm_num) (sqrt_nonneg _)
  have c := mul_le_mul_of_nonneg_left ((sin_le g.1).trans g.2) (sqrt_nonneg (1-BandRead.rate 48 3))
  have w := sub_le_sub b (c.trans (mul_le_mul_of_nonneg_right roots.2 (by norm_num)))
  exact ⟨le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num)
    (w.trans (le_max_right 0 _)) 2), h.trans (by norm_num)⟩

end ClockNetwork.Band48
