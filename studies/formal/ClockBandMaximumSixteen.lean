import Formal.ClockBandMaximumDecision

/-!
Double-angle certificates for the sharp rate at rank three with sixteen calibrated ticks. All interval endpoints are rational.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BandMaximum
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site node atom band localClock)
open ToneRead (spin)
open ExchangeRead (angle shifted contrast)
open ExchangeLimit (Grid Separated)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] {d r m n : ℕ} {s t : ℝ}
variable {i j : Fin d} {x y : Site d} {F H : Site d → ℝ}


theorem halve {x a b : ℝ} (p : 0 ≤ x) (q : x ≤ π/2)
    (y : 2*a^2 ≤ 1+cos (2*x)) (z : 1+cos (2*x) ≤ 2*b^2)
    (g : 0 ≤ b) : cos x ∈ Set.Icc a b := by
  have r := cos_nonneg_of_mem_Icc (show x ∈ Set.Icc (-(π/2)) (π/2) from
    ⟨by linarith only [p,pi_pos],q⟩)
  rw [cos_two_mul] at y z
  constructor <;> nlinarith

theorem half_angle :
    cos (π/16) ∈ Set.Icc (9807852804032/10^13:ℝ) (9807852804033/10^13:ℝ) := by
  have e := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have b := sqrt_nonneg 2
  have u : (141421356237309/10^14:ℝ) ≤ √2 ∧ √2 ≤ 141421356237310/10^14 := by
    constructor <;> nlinarith
  have g : cos (π/8) ∈ Set.Icc (92387953251128/10^14:ℝ) (92387953251130/10^14:ℝ) := by
    apply halve (by positivity) (by linarith [pi_pos]) _ _ (by norm_num)
    all_goals rw [show 2*(π/8) = π/4 by ring,cos_pi_div_four];linarith only [u.1,u.2]
  apply halve (by positivity) (by linarith [pi_pos]) _ _ (by norm_num)
  all_goals rw [show 2*(π/16) = π/8 by ring];linarith only [g.1,g.2]

theorem tangent :
    cot (π/32) ∈ Set.Icc (101531703876/10^10:ℝ) (101531703877/10^10:ℝ) := by
  have x : 0 < sin (π/32) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have y : 0 < cos (π/32) := cos_pos_of_mem_Ioo
    (by constructor <;> linarith [pi_pos])
  have h := half_angle
  rw [show π/16 = 2*(π/32) by ring,cos_two_mul] at h
  have a := sin_sq_add_cos_sq (π/32)
  rw [cot_eq_cos_div_sin]
  refine ⟨(le_div_iff₀ x).mpr ?_,(div_le_iff₀ x).mpr ?_⟩
  · apply le_of_sq_le_sq _ y.le
    rw [mul_pow]
    linarith only [h.1,a]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  linarith only [h.2,a]

theorem interval :
    rate 3 16 ∈ Set.Icc (605762191537/10^12:ℝ) (605762191539/10^12:ℝ) := by
  norm_num [rate,PhaseCircle.constant,PhaseCircle.half,Set.mem_Icc]
  constructor <;> linarith only [tangent.1,tangent.2]

end ClockNetwork.BandMaximum
