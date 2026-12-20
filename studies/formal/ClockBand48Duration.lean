import Formal.ClockBand48Detection

/-!
Keep the finite-clock size fixed. The usable half-window grows linearly with the denominator, with explicit constants.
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


def reach (D : ℕ) := 0.323188 * (D:ℝ)/552 - π/4

theorem constants :
    QuadraticLadder.radius 48 = 552 ∧ QuadraticLadder.bound 48 3 = 5/16 := by
  norm_num [QuadraticLadder.radius,QuadraticLadder.bound]

theorem budget (u : 1342 ≤ D) :
    0 ≤ reach D ∧ angle 48 D (reach D) = 0.323188 := by
  have p : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have e : (1342:ℝ) ≤ D := by exact_mod_cast u
  unfold reach
  constructor
  · linarith only [e,pi_lt_d4]
  rw [angle,QuadraticLadder.size,PhaseAccuracy.budget,constants.1]
  push_cast
  field_simp
  ring

theorem duration (u : 1342 ≤ D) :
    Horizon.Wins 48 3 D (reach D) ∧
    Horizon.limit 48 3 D ∈ Set.Icc (reach D) (π*D) ∧
    ¬Commute (Epoch.law (Epoch.gather (Freq 48 D))) (mat (report 48 3)) := by
  have v : 2*QuadraticLadder.radius 48 < D := by rw [constants.1];omega
  obtain ⟨a,b⟩ := budget u
  have h : angle 48 D (reach D) ∈ Set.Icc 0 (π/2) := by
    rw [b]; exact ⟨by norm_num,by linarith only [pi_gt_three]⟩
  have e : QuadraticLadder.bound 48 3 < margin 48 3 D (reach D) := by
    rw [constants.2,Horizon.margin,b]
    linarith only [interval.1]
  have i := Horizon.witness (by decide : 0 < 3) (by decide) v a h e
  exact ⟨i,Horizon.bracket (by decide) (by decide) v i,
    (Horizon.separation (by decide) (by decide) v a h e).2⟩

end ClockNetwork.Band48
