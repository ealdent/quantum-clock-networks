import Formal.ClockDateReaderConversion

/-!
At fixed size, optimizing the dates and the reader together still leaves a total error of order one over the grid denominator squared. An energy-conserving reader attains this order.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateReader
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
open QuadraticLadder (left)


theorem every (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m)
    (u : 0 < D) (τ : Fin m → ℝ) (V : Fin m → Operator (Site d)) (t : Reservoir.POVM V) :
    (r:ℝ)*leakage d m d ≤ 2*m*(D:ℝ)^2 * errors V (ScheduleGap.dates r (QuadraticLadder.left d D) τ) := by
  have a := ScheduleGap.readings (by omega) (by omega) h (QuadraticLadder.left d D) τ
  have x := converse (Nat.cast_nonneg r) a.state
    (dates (BandMaximum.threshold (by omega) (by omega) h).1 _ _) t
  rw [Fintype.card_fin] at x
  have b := (ScheduleGap.clock p q h u).1 τ
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left x (sq_nonneg (D:ℝ))]

theorem exists_reader (p : 2 ≤ r) (q : 3 ≤ m) (h : d = r*m) (u : 0 < D) :
    ∃ τ : Fin m → ℝ, ∃ V : Fin m → Operator (Site d),
      Legal (QuadraticLadder.H d D) V ∧
      (D:ℝ)^2 * errors V (ScheduleGap.dates r (QuadraticLadder.left d D) τ) ≤
        60*r*π*(m:ℝ)^5*ScheduleGap.high d r m := by
  obtain ⟨τ,z⟩ := (ScheduleGap.clock p q h u).2
  have a := ScheduleGap.readings (by omega) (by omega) h (QuadraticLadder.left d D) τ
  obtain ⟨v,b⟩ := available (Nat.cast_nonneg r) a.state
    (dates (BandMaximum.threshold (by omega) (by omega) h).1 _ _)
    (fun _ => ExchangeRead.fixed_rotate (QuadraticLadder.stationary d D r) _)
    ⟨0,by omega⟩
  refine ⟨τ,_,v,?_⟩
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_left b (sq_nonneg (D:ℝ))]

end ClockNetwork.DateReader
