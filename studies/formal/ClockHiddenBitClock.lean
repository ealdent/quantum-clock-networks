import Formal.ClockHiddenBitFree

/-!
Realize the five legal words inside every clock with two or more
ticks. Only the second source moves orthogonally to its pin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.HiddenBit
open Readout Resonance Register Offset Apparatus Grouped

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]
variable (φ ψ : Source d) {G : Operator X} {δ : ℝ} (Q : Pair G δ)
variable (s : SymmetricOp G) (h : weight φ = 1) (k : weight ψ = 1)

open Spectrum Selection
local notation "A" => Register.left Q d
local notation "B" => Register.right Q d
include h k
theorem physical_block (hd : 2 ≤ d) :
    Nonempty (Block (Stationary.free G d) (Stationary.prepTerm φ ψ Q)
      (Storage.lamp d (Bank d X)) (Register.total d δ)) := by
  letI : Fact (1 < d) := ⟨hd⟩
  obtain ⟨β,v,g⟩ := directions ψ k true
  have z : Rate ψ β 1 := g
  have m : Rate φ φ 0 := by simp [Rate,dot_self,h]
  have b : weight (initialState A B) = 1 := signal_unit A B 0 0
  have j : Rate (initialState A B) (initialState A B) 0 := by simp [Rate,dot_self,b]
  have u : φ ≠ 0 := by rw [Ne,← weight_zero,h]; norm_num
  have n : initialState A B ≠ 0 := by rw [Ne,← weight_zero,b]; norm_num
  refine ⟨embed A B φ β (initialState A B),embed_free φ β Q,?_,?_,last_lit _ _ _ _ _,
    column_lit _ _ _ _ _⟩
  · intro f
    simp only [Stationary.prepTerm,embed,LinearMap.coe_mk,AddHom.coe_mk,
      Spectrum.mode,map_sum,map_smul,invariant A B φ ψ h k m z j,transpose_block]
  rw [at_last]
  exact Storage.stored_sheet A B φ β (initialState A B) u v n

include s in
theorem clock (hd : 2 ≤ d) :
    Nonempty (Twins (Stationary.free G d) (Stationary.prepTerm φ ψ Q)
      (Storage.lamp d (Bank d X)) (Register.total d δ)) := by
  obtain ⟨D⟩ := physical_block φ ψ Q h k hd
  exact D.pair (lift_sym _ (Offset.conserves Q s d).herm) (Offset.symmetric _ _ _ _)

end ClockNetwork.HiddenBit
