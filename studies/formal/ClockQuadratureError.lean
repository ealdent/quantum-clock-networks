import Formal.ClockQuadratureFive

/-!
Center the four readings using the same estimated
baseline. The comparison is entirely in real arithmetic,
including fractions on the boundary of the error box.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Quadrature
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection Witness ClockTrials
open scoped ComplexConjugate
variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
variable {A : X → ℝ} {B : Y → ℝ} {ρ : Mat (X × Y)}
variable {i j : X × Y} {s t g a b ε : ℝ} {z : ℂ} {f : Bool}
open Real
variable {w : Fin 5 → ℝ} {x y : ℝ}

def first (w : Fin 5 → ℝ) := w 0 - w 2
def center (w : Fin 5 → ℝ) (k : Fin 5) := 2*w k - w 0 - w 2
def score (w : Fin 5 → ℝ) := first w * center w 4 - center w 1 * center w 3
def decideSign (w : Fin 5 → ℝ) := decide (0 < score w)

theorem errors (p : ∀ k, |w k - record b x y f k| ≤ ε) :
    |first w - 2*x| ≤ 2*ε ∧
    |center w 1 - 2*y| ≤ 4*ε ∧
    |center w 3 + 2*ToneRead.signed f y| ≤ 4*ε ∧
    |center w 4 - 2*ToneRead.signed f x| ≤ 4*ε := by
  have a := abs_le.mp (p 0)
  have c := abs_le.mp (p 1)
  have d := abs_le.mp (p 2)
  have e := abs_le.mp (p 3)
  have k := abs_le.mp (p 4)
  simp [record] at a c d e k
  simp only [first,center,abs_le]
  constructor
  · constructor <;> linarith only [a,d]
  constructor
  · constructor <;> linarith only [a,c,d]
  constructor
  · constructor <;> linarith only [a,e,d]
  constructor <;> linarith only [a,d,k]

theorem agree {p q u v z : ℝ} (g : |p-z| ≤ u) (h : |q-z| ≤ v) :
    z^2 - u^2 - v^2 ≤ 2*(p*q) := by
  have a := pow_le_pow_left₀ (abs_nonneg _) g 2
  have b := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at a b
  nlinarith only [a,b,sq_nonneg (p+q-z)]

theorem exact_score (b x y : ℝ) (f : Bool) :
    score (record b x y f) = ToneRead.signed f (4*(x^2+y^2)) := by
  cases f <;> simp [score,center,first,record,ToneRead.signed] <;> ring

end ClockNetwork.Quadrature
