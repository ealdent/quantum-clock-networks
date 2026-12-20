import Formal.ClockScheduleGapImpossible

/-!
Use equally spaced dates at the optimizing delay. Their unavoidable total overlap gives an explicit lower bound on the loss in success probability.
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


theorem scaled (p : 0 < d) (m : ℕ) (u : 0 < D) :
    leakage d m d ≤ (D:ℝ)^2 * leakage d m (D+d-1) := by
  have i : D+d-1 ≤ D*d := by
    have : D+d ≤ D*d+1 := by nlinarith
    omega
  have t : (((D+d-1:ℕ):ℝ))^2 ≤ (D:ℝ)^2*d^2 := by
    rw [← mul_pow,← Nat.cast_mul];gcongr
  have v : (1:ℝ) ≤ (D:ℝ)^2 := one_le_pow₀ (by exact_mod_cast u)
  have y : 1+4*(m:ℝ)^2*((D+d-1:ℕ):ℝ)^2 ≤ (D:ℝ)^2*(1+4*(m:ℝ)^2*d^2) := by
    linarith only [v,mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 4*(m:ℝ)^2)]
  rw [leakage,leakage,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (m:ℝ)^2*d^4)]

theorem penalty (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m) (u : 0 < D) :
    leakage d m (D+d-1) ≤ 60*π*(m:ℝ)^5*(BandMaximum.rate r m - optimal d r D) := by
  obtain ⟨s,z⟩ := BentMaximum.best d r u
  obtain ⟨v,e⟩ := BandMaximum.threshold (by omega) (by omega) h
  have a := BandClock.source (by omega) v
  have b := CircleStability.calendar a (by omega) e.le (Freq d D) s
  have w := irregular p q h u (fun x => 2*x.val*s)
  refine w.trans (b.trans_eq ?_)
  rw [CircleStability.loss,QuadraticLadder.pure (by omega) v,BandMaximum.rate,← z,guarantee]
  ring

end ClockNetwork.ScheduleGap
