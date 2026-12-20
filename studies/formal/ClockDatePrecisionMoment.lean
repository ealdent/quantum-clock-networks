import Formal.ClockDatePrecisionSensitivity

/-!
A finite discrete antiderivative computes the mean and variance of the quadratic displacement on every equally populated ladder.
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


def center (b : ℝ) := (b-1)*(b-2)/6
def variance (b : ℝ) := (b^2-1)*(b^2-4)/180
def motion (b x : ℝ) := x*(b-1-x)

def first (b t : ℝ) := (b-1)*t*(t-1)/2 - t*(t-1)*(2*t-1)/6

def second (b t : ℝ) :=
  t*(t-1)*(2*t-1)*(3*t^2-3*t-1)/30 -
  2*(b-1)*(t*(t-1)/2)^2 +
  ((b-1)^2 + 2*center b)*t*(t-1)*(2*t-1)/6 -
  2*center b*(b-1)*t*(t-1)/2 + t*center b^2

theorem increment (b t : ℝ) :
    first b (t+1) - first b t = motion b t ∧
    second b (t+1) - second b t = (motion b t - center b)^2 := by
  constructor
  · unfold first motion;ring
  unfold second motion
  ring

theorem mean (d : ℕ) : ∑ i : Fin d, (bow i:ℝ) = d * center d := by
  have a (i : Fin d) : (bow i:ℝ) = first d ((i.val+1:ℕ):ℝ) - first d i.val := by
    rw [Nat.cast_add,Nat.cast_one,(increment _ _).1,bow,motion]
    push_cast;rfl
  simp_rw [a]
  rw [Fin.sum_univ_eq_sum_range (fun i => first d ((i+1:ℕ):ℝ) - first d i),
    sum_range_sub (fun i : ℕ => first d i)]
  unfold first center
  push_cast
  ring

theorem spread (d : ℕ) :
    ∑ i : Fin d, ((bow i:ℝ)-center d)^2 = d * variance d := by
  have a (i : Fin d) : ((bow i:ℝ)-center d)^2 =
      second d ((i.val+1:ℕ):ℝ) - second d i.val := by
    rw [Nat.cast_add,Nat.cast_one,(increment _ _).2,bow,motion]
    push_cast;rfl
  simp_rw [a]
  rw [Fin.sum_univ_eq_sum_range (fun i => second d ((i+1:ℕ):ℝ) - second d i),
    sum_range_sub (fun i : ℕ => second d i)]
  unfold second variance center
  push_cast
  ring

end ClockNetwork.DatePrecision
