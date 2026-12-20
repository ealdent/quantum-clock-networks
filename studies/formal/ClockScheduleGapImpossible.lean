import Formal.ClockScheduleGapDates

/-!
A positive overlap is unavoidable even with irregularly spaced calibrated dates. This rules out every m-outcome perfect measurement on the detuned band.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ScheduleGap
open Readout Resonance Register Offset Apparatus Grouped

open Real EnergyShell BinaryStates BinaryPurity Selection Witness
open BandClock (Site band)
open ToneRead (spin)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {I J : Type} [Fintype I] [Fintype J] {m d r n : ℕ}
variable {z : I → J → ℂ} {i j : J} {x y : I}
variable {A : Fin m → Fin d → ℂ} {k l : Fin d}
variable {a b c f : ℂ} {B : ℝ}
variable {G : Fin d → ℝ} {u v w y' : Fin d} {τ : Fin m → ℝ} {N D : ℕ}
open QuadraticLadder (left)
variable {L : ℕ}
open TickLimit (Readings sumState)
open QuadraticLadder (diagonalMass)
variable {Z : Type} [Fintype Z] {ρ : Mat Z} {U : I → Mat Z}


def leakage (d m N : ℕ) := (m:ℝ)^2 / ((1+4*(m:ℝ)^2*N^2)*d^4)

theorem positive (p : 0 < d) (q : 0 < m) (N : ℕ) : 0 < leakage d m N := by
  unfold leakage
  positivity

theorem necessary (p : 0 < r) (q : 0 < m) (h : d = r*m)
    (g : Lock m N G) (τ : Fin m → ℝ) :
    leakage d m N ≤ TickLimit.cross (dates r G τ) := by
  have e : 0 < d := h.symm ▸ Nat.mul_pos p q
  rw [leakage,div_le_iff₀' (by positivity),mul_assoc (1+4*(m:ℝ)^2*N^2)]
  exact (locked h τ g).trans (mul_le_mul_of_nonneg_left (transfer p q h G τ) (by positivity))

theorem irregular (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m)
    (u : 0 < D) (τ : Fin m → ℝ) :
    leakage d m (D+d-1) ≤ TickLimit.cross (dates r (left d D) τ) :=
  necessary (by omega) (by omega) h (quadratic q (h.symm ▸ Nat.mul_le_mul_right m p) u) τ

theorem impossible (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m)
    (u : 0 < D) (τ : Fin m → ℝ) :
    ¬ ∃ M, TickLimit.Reads M (dates r (left d D) τ) := by
  rintro ⟨M,a⟩
  have y := readings (by omega) (by omega) h (left d D) τ
  have z := irregular p q h u τ
  rw [TickLimit.no_cross (TickLimit.apart y a)] at z
  exact (positive (by nlinarith : 0 < d) (by omega : 0 < m) _).not_ge z

theorem forty_eight (τ : Fin 16 → ℝ) :
    ¬ ∃ M, TickLimit.Reads M (dates 3 (left 48 552000) τ) :=
  impossible (by decide) (by decide) (by decide) (by decide) τ

end ClockNetwork.ScheduleGap
