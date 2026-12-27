import Formal.ClockCompressedPhysical

/-!
Use exact natural arithmetic to count labels at the two first
passing lengths for the six-tick tasks.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Compressed
open Readout Resonance Register Offset Apparatus

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Reservoir Flag
local instance : Fact (2 < 6) := ⟨by decide⟩
set_option synthInstance.maxSize 1024
variable (φ ψ : Source 6) (f : weight φ = 1) (l : weight ψ = 1)
variable (x z y : ZMod 6)
local notation "A₆" => left sixBanks 6
local notation "B₆" => right sixBanks 6

theorem guess_dimension :
    Fintype.card (Bin 393 1) ≤ 1963358906549983334527748040334350296047138671397153 :=
  (smaller 393 1).trans (by norm_num [limit,ways])

theorem event_dimension :
    Fintype.card (Bin 263 1) ≤ 1405683107673021919362381188951716355836913055833 :=
  (smaller 263 1).trans (by norm_num [limit,ways])

include f l in
theorem six_guess :
    let Q := diluted 393 (reader 6 1)
    Reservoir.common 1 φ ψ sixBanks (packed 393 1) Q ∧
    Flag.optimum 6 1 1 - 0.0001 ≤ Flag.guess Q 1 A₆ B₆ y 1 ∧
    Real.sqrt (packed 393 1).variance ≤ 702.44482 :=
  ⟨local_rule 1 φ ψ sixBanks ring_sym f l 6 _ 393,
    (Grouped.six_guess φ ψ f l 393 y).2.mpr le_rfl,
    by rw [(embed _ _).same_variance];exact Grouped.guess_spread.2⟩

include f l in
theorem six_event (e : x ≠ z) :
    ∃ Q : Meter 2 (Window 6),
      Reservoir.common 1 φ ψ sixBanks (packed 263 1) Q ∧
      Real.sqrt 3/5 - 0.0001 ≤ |impact A₆ B₆ 1 x z y 1 Q 0| ∧
      Real.sqrt (packed 263 1).variance ≤ 470.67369 := by
  obtain ⟨M,_,t⟩ := Grouped.six_event φ ψ f l 263 x z y e
  exact ⟨diluted 263 M,local_rule 1 φ ψ sixBanks ring_sym f l 2 M _,
    t.mpr le_rfl,by rw [(embed _ _).same_variance];exact Grouped.event_spread.2⟩

end ClockNetwork.Compressed
