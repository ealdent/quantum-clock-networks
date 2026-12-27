import Formal.ClockDatePrecisionCentered

/-!
The centered schedule has a closed second moment. The same sharp reader controls every conditional error and the error under a uniform choice of date.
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


def moment (m : ℕ) := ((m:ℝ)^2-1)/3*(π/m)^2

theorem calendar (m : ℕ) : ∑ x : Fin m, date x ^ 2 = (m:ℝ)*moment m := by
  let f (n : ℕ) := (((2*(n:ℝ)-m)^3/6)-(n:ℝ)/3)*(π/m)^2
  have z (x : Fin m) : date x ^ 2 = f (x.val+1)-f x.val := by
    rw [date]
    dsimp [f]
    push_cast;ring
  simp_rw [z]
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)-f i),sum_range_sub f,moment]
  dsimp only [f]
  push_cast
  ring

def individual (d m D : ℕ) :=
  (((m:ℝ)-1)*(π/m))^2*(variance d/D^2)

def expected (d m D : ℕ) := moment m*(variance d/D^2)
def averageError (V : Fin m → Operator (Site d)) (U : Fin m → Mat (Site d)) :=
  DateReader.errors V U / m

theorem nonnegative (a : 0 < d) : 0 ≤ variance d := by
  apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr a : (0:ℝ)<d)
  rw [← spread]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem risk (p : 0 < r) (q : 0 < m) (h : d = r*m) (D : ℕ)
    {V : Fin m → Operator (Site d)} (g : TickLimit.Reads V (ideal d r m)) :
    (∀ x, DateReader.mistake V (actual d r m D) x ≤ individual d m D) ∧
    averageError V (actual d r m D) ≤ expected d m D := by
  have a := (BandMaximum.threshold p q h).1
  have b (x : Fin m) : DateReader.mistake V (actual d r m D) x ≤
      date x ^ 2 * (variance d / D^2) :=
    guarantee (t:=date x) p a (g.1.1 x) ((g.2 x x).trans (if_pos rfl)) D
  constructor
  · intro x
    apply (b x).trans
    rw [individual,← sq_abs (date x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (width x) 2)
      (div_nonneg (nonnegative (p.trans_le a)) (sq_nonneg _))
  rw [averageError,DateReader.errors,expected,div_le_iff₀' (by positivity),← mul_assoc,
    ← calendar,sum_mul]
  exact sum_le_sum fun i _ => b i

end ClockNetwork.DatePrecision
