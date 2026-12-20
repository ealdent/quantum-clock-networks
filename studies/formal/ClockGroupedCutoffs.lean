import Formal.ClockGroupedScores

/-!
The 28-ladder reference has the same two first passing lengths as
the larger basis construction. Bound the actual energy spread here.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Reservoir Flag
local instance : Fact (2 < 6) := ⟨by decide⟩
set_option synthInstance.maxSize 1024
variable (φ ψ : Source 6) (f : weight φ = 1) (l : weight ψ = 1)
variable (n : ℕ) [NeZero n] (x z y : ZMod 6)
local notation "A₆" => left sixBanks 6
local notation "B₆" => right sixBanks 6

include f l in
theorem six_guess :
    let Q := diluted n (reader 6 1)
    Reservoir.common 1 φ ψ sixBanks (reference n 1) Q ∧
      (Flag.optimum 6 1 1 - 0.0001 ≤ Flag.guess Q 1 A₆ B₆ y 1 ↔ 393 ≤ n) :=
  ⟨local_rule 1 φ ψ sixBanks ring_sym f l n _, (guessing_physical φ ψ n y).2⟩

include f l in
theorem six_event (e : x ≠ z) :
    ∃ M : Meter 2 (Window 6),
      Reservoir.common 1 φ ψ sixBanks (reference n 1) (diluted n M) ∧
      (Real.sqrt 3/5 - 0.0001 ≤ |impact A₆ B₆ 1 x z y 1 (diluted n M) 0| ↔ 263 ≤ n) := by
  obtain ⟨M,_,k⟩ := binary_physical φ ψ n x z y e
  exact ⟨M,local_rule 1 φ ψ sixBanks ring_sym f l n M,k⟩

theorem guess_spread :
    702.44481 ≤ Real.sqrt (reference 393 1).variance ∧
    Real.sqrt (reference 393 1).variance ≤ 702.44482 := by
  rw [Real.le_sqrt (by norm_num) (Reference.nonnegative _),Real.sqrt_le_iff]
  norm_num [variance,Reservoir.spread,Reservoir.matchRate,Reservoir.step]

theorem event_spread :
    470.67368 ≤ Real.sqrt (reference 263 1).variance ∧
    Real.sqrt (reference 263 1).variance ≤ 470.67369 := by
  rw [Real.le_sqrt (by norm_num) (Reference.nonnegative _),Real.sqrt_le_iff]
  norm_num [variance,Reservoir.spread,Reservoir.matchRate,Reservoir.step]

end ClockNetwork.Grouped
