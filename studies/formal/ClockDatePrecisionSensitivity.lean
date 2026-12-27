import Formal.ClockDatePrecisionAffinity

/-!
Compare the same perfect reader on two different generators. All common energy offsets cancel, so one may center the displacement before taking its second moment.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DatePrecision
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open BandClock (band Site atom)
variable {d r m D : ℕ} {F L : Z → ℝ} {s : ℝ}
open Real
open ScheduleGap (leakage)
open QuadraticLadder (bow left Freq)
open ExchangeRead (shifted)
open PhaseAccuracy (twist)
variable {G : Z → ℝ} {t : ℝ} {u : Z → ℂ}


def deviation (ρ : Mat Z) (F G : Z → ℝ) (c : ℝ) :=
  ∑ i, (G i-F i-c)^2 * (ρ i i).re

omit [Fintype Z] in
theorem law (F G : Z → ℝ) (c t : ℝ) (ρ : Mat Z) :
    shifted G ρ t = rotate (twist (fun i => (G i-F i-c)*t)) (shifted F ρ t) := by
  ext i j : 1
  rw [ExchangeRead.entry,rotate,ExchangeRead.entry,twist,twist,
    ToneRead.conj_spin,← mul_assoc,mul_right_comm _ (ρ i j),← ToneRead.add,← ToneRead.add]
  congr 2
  unfold ExchangeRead.angle
  ring

omit [Fintype Z] in
theorem fixed (F : Z → ℝ) (t : ℝ) (ρ : Mat Z) (i : Z) :
    shifted F ρ t i i = ρ i i := by
  rw [ExchangeRead.shifted,rotate,mul_right_comm,unit_cancel
    (show UnitPhases (ExchangeRead.phase F t) from fun _ => ToneRead.unit _),one_mul]

theorem sensitivity (g : Effect T) (h : State ρ) (w : probability T (shifted F ρ t) = 1)
    (G : Z → ℝ) (c : ℝ) :
    1 - probability T (shifted G ρ t) ≤ t^2*deviation ρ F G c := by
  rw [law F G c t ρ]
  refine (certain g (show State (shifted F ρ t) from ExchangeRead.rotate_state h (fun _ => ToneRead.unit _)) w _).trans_eq ?_
  rw [deviation,mul_sum]
  exact sum_congr rfl fun i _ => by rw [fixed];ring

end ClockNetwork.DatePrecision
