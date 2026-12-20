import Formal.ClockScheduleGapPenalty

/-!
At fixed level count and rank, both the optimal loss and the smallest total overlap have inverse-square order in the grid denominator. No compactness of the schedule set is needed.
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
open BandMaximum (guarantee)
open BentMaximum (optimal)
open QuadraticLadder (Freq)


def low (d m : ℕ) := leakage d m d / (60*π*(m:ℝ)^5)
def high (d r m : ℕ) := (BandMaximum.rate r m - 1/2) *
    ((QuadraticLadder.radius d:ℝ)*(π/m))^2/2

theorem small (p : 0 < r) (q : 0 < m) (h : d = r*m) (u : 0 < D) :
    (D:ℝ)^2 * (BandMaximum.rate r m - guarantee d r D (π/m)) ≤ high d r m := by
  have z := BentMaximum.lower p q h D
  have x : BandMaximum.rate r m - guarantee d r D (π/m) ≤
      (BandMaximum.rate r m - 1/2)*BentMaximum.error d D m := by linarith only [z]
  apply (mul_le_mul_of_nonneg_left x (sq_nonneg (D:ℝ))).trans_eq
  rw [BentMaximum.error,QuadraticLadder.size,high]
  field_simp

theorem order (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m) (u : 0 < D) :
    0 < low d m ∧
    low d m ≤ (D:ℝ)^2 * (BandMaximum.rate r m - optimal d r D) ∧
    (D:ℝ)^2 * (BandMaximum.rate r m - optimal d r D) ≤ high d r m := by
  have x : 0 < d := by nlinarith
  have y : 0 < m := by omega
  have w := (scaled x m u).trans (mul_le_mul_of_nonneg_left (penalty p q h u)
    (sq_nonneg (D:ℝ)))
  refine ⟨div_pos (positive x y d) (by positivity), (div_le_iff₀' (by positivity)).mpr ?_,
    le_trans ?_ (small (by omega) y h u)⟩
  · exact w.trans_eq (by ring)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (BentMaximum.upper d r u _) _) (sq_nonneg _)

theorem clock (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m) (u : 0 < D) :
    (∀ τ : Fin m → ℝ, leakage d m d ≤ (D:ℝ)^2 * TickLimit.cross (dates r (left d D) τ)) ∧
    ∃ τ : Fin m → ℝ, (D:ℝ)^2 * TickLimit.cross (dates r (left d D) τ) ≤
      60*π*(m:ℝ)^5*high d r m := by
  refine ⟨fun τ => (scaled (by nlinarith) m u).trans
    (mul_le_mul_of_nonneg_left (irregular p q h u τ) (sq_nonneg _)),?_⟩
  obtain ⟨v,e⟩ := BandMaximum.threshold (by omega) (by omega) h
  have b := CircleStability.calendar (BandClock.source (by omega) v) (by omega) e.le
    (Freq d D) (π/m)
  refine ⟨fun k => 2*k.val*(π/m),le_trans (mul_le_mul_of_nonneg_left b (sq_nonneg _)) ?_⟩
  have a := small (by omega) (by omega) h u
  rw [CircleStability.loss,QuadraticLadder.pure (by omega) v]
  rw [BandMaximum.rate,guarantee] at a
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 60*π*(m:ℝ)^5))

end ClockNetwork.ScheduleGap
