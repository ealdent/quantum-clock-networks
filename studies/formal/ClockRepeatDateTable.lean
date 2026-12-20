import Formal.ClockRepeatDateCounting

/-!
Compute the two convolutions and squared norms by a table of twelve ordered pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

def hit (a b : Port) : ℤ := if a.val=b.val then 1 else 0

def edge (a b : Port) := hit b 2 - hit a 3

def row (a b : Port) := 4 - 2*hit b 2 - 2*hit a 3 - 6*hit a 2 - 6*hit b 3

def link (i j a b : Port) := hit b i - hit a j

set_option maxHeartbeats 800000 in
theorem table : ∀ a b : Port, a.val ≠ b.val →
    2*pairs (fun i j => edge i j * link i j a b) = row a b ∧
    2*pairs (fun i j => row i j * link i j a b) = -32*edge a b := by
  simp only [pairs,Fin.sum_univ_four]
  decide

theorem norms : 2*pairs (fun i j => edge i j * edge i j) = 8 ∧
    2*pairs (fun i j => row i j * row i j) = 256 := by
  simp only [pairs,Fin.sum_univ_four]
  decide

theorem sum_int (v : Port → Port → ℤ) :
    ∑ p : Perm, (v (p 2) (p 3) : ℂ) = ((2 * pairs v : ℤ) : ℂ) := by
  rw [count (fun a b => (v a b : ℂ))]
  simp [pairs,Int.cast_sum,apply_ite ((↑) : ℤ → ℂ)]

end ClockNetwork.RepeatDate
