import Formal.ClockWitnessNoCopy

/-!
The additive bank Hamiltonian gives exactly the required energy
slope at every pair of counts, including unequal counts.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable {G : Operator X} {δ : ℝ} (P : Pair G δ)
variable (H : Operator Y) (Q : Meter d Y)

theorem bank_ladder (d : ℕ) [NeZero d] :
    Ladder (independentOp (copies G (Slots d))) (left P d) (right P d) (total d δ) δ := by
  intro z
  have h := pair_energy (copies G (Slots d)) _ _ _ _ (left_energy z.1 P) (right_energy z.2 P)
  rw [show total d δ - level δ z.1 + level δ z.2 = total d δ + shift z.1 z.2 * δ by
    unfold shift level;ring] at h
  exact h

theorem bank_stationary {I : Type} [Fintype I] (p : δ ≠ 0) (hd : 1 < d)
    (u : I → (Bank d X × Bank d X) × Y → ℂ) (r : I → ℝ)
    (h : ∀ i, Eigen (joined (independentOp (copies G (Slots d))) H) (r i) (u i))
    (n : ∑ i, weight (u i) = 1) (z : ∑ i, success (left P d) (right P d) (u i) = 1) :
    ∑ i, guess (left P d) Q (u i) = 1 / d :=
  stationary (bank_ladder P d) p H Q hd u r h n z

section
local instance : Fact (2 < (6:ℕ)) := ⟨by decide⟩
set_option synthInstance.maxSize 256
theorem six_hidden {I : Type} [Fintype I] (M : Meter 6 Y)
    (u : I → (Bank 6 (Basis 6 4) × Bank 6 (Basis 6 4)) × Y → ℂ) (r : I → ℝ)
    (h : ∀ i, Eigen (joined (independentOp (copies (ringOp 6 4) (Fin 5))) H) (r i) (u i))
    (n : ∑ i, weight (u i) = 1)
    (z : ∑ i, success (left sixBanks 6) (right sixBanks 6) (u i) = 1) :
    ∑ i, guess (left sixBanks 6) M (u i) = 1 / 6 := by
  simpa using bank_stationary sixBanks H M spacing_pos.ne' (by decide) u r h n z
end

end ClockNetwork.Witness
