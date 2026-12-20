import Formal.ClockHorizonEnergy

/-!
Fix the rank and vary the denominator. The controlled start-time window and the period grow in exact proportion.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Horizon
open Readout Resonance Register Offset Apparatus Grouped

open BandDetune BandClock OrbitRead CircuitRead Batch BinaryStates BinarySign EnergyShell Selection Witness
open ToneRead (spin signed)
open scoped ComplexConjugate Kronecker
variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J]
variable {r d n : ℕ} {i j : Fin d} {s t : ℝ} {f e : Bool}
variable {x y : Site d} {k l : Fin r}
variable {m c b K : ℕ}
variable {A B G : Fin d → ℝ} {δ η β : ℝ}
variable {F : Z → ℝ} {ρ : Mat Z}

open GridRadius (Best Hidden Fits Ends Feasible)
open CompactGrid (Supports Least)
open TwoRead (Weak)
variable {v : Fin d → ℤ} {R D : ℕ}

open Real
open GridRadius (code)
open FiniteLadder (OnGrid)
variable {τ ε : ℝ}

open QuadraticLadder (radius bow Freq H size bound flag)
open PhaseAccuracy (Safe budget)
variable {θ : ℝ}


def scale (d r D : ℕ) := (D:ℝ)/(2*radius d*r)

theorem positive (h : 3 ≤ d) : 0 < radius d := by
  have u : 2 ≤ d-1 := by omega
  have t : 2^2 ≤ (d-1)^2 := Nat.pow_le_pow_left u _
  unfold QuadraticLadder.radius
  omega

theorem enough (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d*r < D) :
    1 ≤ scale d r D := by
  have v := positive (by omega : 3 ≤ d)
  rw [scale,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast u.le

theorem exact_scale (p : 0 < r) (q : 4*r ≤ d) (D : ℕ) :
    EpochPeriod.length D = 4*π*radius d*r*scale d r D := by
  have v := positive (by omega : 3 ≤ d)
  rw [EpochPeriod.length,scale]
  field_simp
  ring

theorem controlled (p : 0 < r) (q : 4*r ≤ d) (u : 2*radius d*r < D) :
    angle d D (scale d r D) ∈ Set.Icc 0 (π/2) ∧ angle d D (scale d r D) ≤ 1/(r:ℝ) := by
  have g := positive (by omega : 3 ≤ d)
  have w := enough p q u
  have h : 0 < D := by omega
  have z : size d D/2 * (4*scale d r D) = 1/(r:ℝ) := by
    rw [QuadraticLadder.size,scale]
    field_simp
    ring
  have k : angle d D (scale d r D) ≤ 1/(r:ℝ) := by
    rw [← z,angle,PhaseAccuracy.budget]
    exact mul_le_mul_of_nonneg_left (by linarith only [w,pi_lt_four])
      (by unfold QuadraticLadder.size;positivity)
  have b : 1/(r:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (r:ℝ))).mpr
    (by rw [one_mul];exact_mod_cast p)
  exact ⟨⟨by unfold angle QuadraticLadder.size PhaseAccuracy.budget Horizon.scale;positivity,k.trans (by linarith [pi_gt_three])⟩,k⟩

end ClockNetwork.Horizon
