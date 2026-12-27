import Formal.ClockDatePrecisionLadder

/-!
Use a centered schedule with the same spacing as the perfect regular clock. The ideal sharp reader can respect the detuned total energy, because its inputs are supported on the matched shell.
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
open BandClock (localClock)


def date (x : Fin m) := (2*(x.val:ℝ)+1-m)*(π/m)

def ideal (d r m : ℕ) := ScheduleGap.dates r (FlatClock.first d) (date (m:=m))
def actual (d r m D : ℕ) := ScheduleGap.dates r (left d D) (date (m:=m))

theorem width (x : Fin m) : |date x| ≤ ((m:ℝ)-1)*(π/m) := by
  have v : (x.val:ℝ)+1 ≤ m := by exact_mod_cast x.isLt
  rw [date,abs_mul,abs_of_nonneg (show 0 ≤ π/m by positivity)]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨by linarith only [Nat.cast_nonneg (α:=ℝ) x.val],by linarith only [v]⟩) (by positivity)

theorem apart (p : 0 < r) (q : 0 < m) (h : d = r*m) :
    TickLimit.Apart (ideal d r m) := by
  obtain ⟨a,b⟩ := BandMaximum.threshold p q h
  have u := (ExchangeLimit.ideal (BandClock.source p a) (localClock d) (π/m) q b.le).mp
    (by rw [BandMaximum.attains p q h,QuadraticLadder.pure p a];ring)
  intro i j n
  have z := ExchangeLimit.common (localClock d) ((1-m:ℝ)*(π/m)) (u i j n)
  have g (x : Fin m) : date x = 2*x.val*(π/m) + (1-m:ℝ)*(π/m) := by rw [date];ring
  simp only [ExchangeLimit.date,ExchangeLimit.compose,← g] at z
  exact z

theorem perfect (p : 0 < r) (q : 0 < m) (h : d = r*m) (D : ℕ) :
    TickLimit.Calibrated (QuadraticLadder.H d D) (ideal d r m) := by
  have g (i : Fin m) : ExchangeRead.Stationary (QuadraticLadder.H d D) (ideal d r m i) :=
    ExchangeRead.fixed_rotate (QuadraticLadder.stationary d D r) _
  have z := ScheduleGap.readings p q h (FlatClock.first d) (date (m:=m))
  exact (TickLimit.upgrade (by rwa [Fintype.card_fin]) z g
    (by rw [Fintype.card_fin]; exact (BandMaximum.threshold p q h).2.le)).2.mp (apart p q h)

end ClockNetwork.DatePrecision
