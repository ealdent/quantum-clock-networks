import Formal.ClockWitnessPriceResult

/-!
A component of a successful phase cloner after separating energy
shifts. For each input-minus-first-output residue, the input indices
are confined to one of the two ordinary differences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Cloning
open Readout Resonance Register Witness

open scoped ComplexConjugate
variable {d : ℕ} [NeZero d] {a : ℝ}

abbrev Row (d : ℕ) := ZMod d → ℂ

structure Piece (d : ℕ) [NeZero d] where
  group : ZMod d → Finset (ZMod d)
  side : ∀ q, group q = stays q ∨ group q = wraps q
  z : ZMod d → Row d
  off : ∀ q i, i ∉ group q → z q i = 0

namespace Piece
variable (A : Piece d)

def total (q : ZMod d) := ∑ i, A.z q i
def load (i : ZMod d) := ∑ q, Complex.normSq (A.z q i)
def mass := ∑ q, weight (A.z q)
def first := weight A.total
def joint := Complex.normSq (∑ q, A.total q)

theorem rows (q : ZMod d) : (A.group q).card ≤ Witness.count q := by
  rcases A.side q with g|g
  · rw [g,stays_card]; exact le_max_right _ _
  rw [g,wraps_card]; exact le_max_left _ _

theorem row_sum (q : ZMod d) : ∑ i ∈ A.group q, A.z q i = A.total q :=
  sum_subset (subset_univ _) (fun i _ h => A.off q i h)

theorem row_mass (q : ZMod d) : ∑ i ∈ A.group q, Complex.normSq (A.z q i) = weight (A.z q) :=
  sum_subset (subset_univ _) (fun i _ h => by rw [A.off q i h,map_zero])

theorem sum_load : ∑ i, A.load i = A.mass := by
  unfold load mass weight
  rw [sum_comm]

end Piece

end ClockNetwork.Cloning
