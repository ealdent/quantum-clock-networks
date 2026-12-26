import Formal.ClockReservoirSix

/-!
Use both explicit integer cutoffs for the same fixed
six-tick physical system. The reference works on all
clock inputs. Target-dependent joint effects are allowed.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Flag
local instance : Fact (2 < 6) := ⟨by decide⟩
set_option synthInstance.maxSize 1024
variable (φ ψ : Source 6) (n : ℕ) [NeZero n] (x z y : ZMod 6)
local notation "A₆" => left sixBanks 6
local notation "B₆" => right sixBanks 6
local notation "r₆" => auxiliary n 1 φ ψ sixBanks ring_sym

theorem guessing_physical :
    let Q := diluted n (reader 6 1)
    common 1 φ ψ sixBanks r₆ Q ∧
      (Flag.optimum 6 1 1 - 0.0001 ≤ Flag.guess Q 1 A₆ B₆ y 1 ↔ 393 ≤ n) := by
  refine ⟨joint_local n _ 1 φ ψ sixBanks ring_sym,?_⟩
  dsimp only
  rw [sub_le_comm,guess_loss _ _ _ zero_le_one le_rfl]
  rw [show (↑(6:ℕ):ℝ) = 6 by norm_num]
  exact six_guess_threshold n

theorem binary_physical (e : x ≠ z) :
    ∃ M : Meter 2 (Window 6),
      common 1 φ ψ sixBanks r₆ (diluted n M) ∧
      (Real.sqrt 3/5 - 0.0001 ≤ |impact A₆ B₆ 1 x z y 1 (diluted n M) 0| ↔ 263 ≤ n) := by
  obtain ⟨M,h⟩ := (Flag.separation A₆ B₆ 1 x z y e zero_le_one le_rfl).1
  refine ⟨M,joint_local n M 1 φ ψ sixBanks ring_sym,?_⟩
  have a := event_loss n 1 x z y zero_le_one le_rfl A₆ B₆ M h
  norm_num [Flag.factor] at a
  rw [sub_le_comm,a,six_event_threshold]

end ClockNetwork.Reservoir
