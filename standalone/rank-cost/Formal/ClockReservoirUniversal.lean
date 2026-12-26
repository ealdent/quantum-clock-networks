import Formal.ClockReservoirLength
import Formal.ClockReservoirSpectrum

/-!
A finite coherent reference for an arbitrary finite
Hamiltonian. One state suffices for all meters, while
the commuting joint effects depend on the requested meter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

variable {H : Operator X} (s : SymmetricOp H)
variable (n : ℕ) [NeZero n] {m : ℕ} [NeZero m]
variable (Q : ZMod m → Operator X) (p : POVM Q)
abbrev Index (X : Type) [Fintype X] := Fin (Fintype.card X)
abbrev Memory (X : Type) [Fintype X] (n : ℕ) := Rack (Index X) n
def levels := (energyBasis s).energy
def cost := sizeSq (levels s) (midpoint (levels s))
def clock := bank n (levels s) (midpoint (levels s))

theorem cost_nonneg : 0 ≤ cost s := cost_nn _ _
theorem exact_cost : (clock s n).variance = spread n * cost s :=
  variance _ _ _
omit [NeZero n] in
theorem dimensions : Fintype.card (Memory X n) = n ^ Fintype.card X := by
  simp [Memory,Rack,Index]

include p in
theorem every_measurement :
    implements H (clock s n) (fun k => mixed m (quality n) (Q k)) :=
  measurement (energyBasis s) (clock s n) (supply n (levels s) (midpoint (levels s))) s Q p

theorem size_cost : error n m * (clock s n).variance ≤ 5*m/14 * cost s := by
  rw [exact_cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (product_bound n m) (cost_nonneg s)

theorem precision (δ : ℝ) (g : 0 < δ) (h : δ ≤ 1) :
    ∃ r : Reference (Memory X (length m δ)), δ*r.variance ≤ 5*m/7*cost s ∧
      error (length m δ) m ≤ δ ∧ ∀ M : ZMod m → Operator X, POVM M →
        implements H r (fun k => mixed m (quality (length m δ)) (M k)) := by
  letI : NeZero (length m δ) := ⟨(length_pos m δ g h).ne'⟩
  obtain ⟨a,b⟩ := tolerance m δ g h
  refine ⟨clock s (length m δ),?_,a,fun M w => every_measurement s _ M w⟩
  rw [exact_cost,← mul_assoc]
  exact mul_le_mul_of_nonneg_right b (cost_nonneg _)

end ClockNetwork.Reservoir
