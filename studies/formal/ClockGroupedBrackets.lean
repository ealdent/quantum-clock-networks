import Formal.ClockGroupedCutoffs

/-!
Give actual units for the remaining uncertainty. The lower estimate
covers all finite references. The explicit construction supplies a
feasible point for the same optimization problem.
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
variable (x z y : ZMod 6)

include f l

theorem guess_interval :
    Real.sqrt (guessCost 1 φ ψ sixBanks 1 y 0.0001 1) ∈
      Set.Icc (8.82796:ℝ) 702.44482 := by
  obtain ⟨M,h⟩ := six_guess φ ψ f l 393 y
  have v := feasible 1 φ ψ sixBanks (nearGuess sixBanks 1 y 0.0001 1) _ _ M (h.mpr le_rfl)
  refine ⟨?_,(Real.sqrt_le_sqrt (csInf_le (priced _ _ _ _ _) v)).trans guess_spread.2⟩
  apply Real.le_sqrt_of_sq_le
  apply le_csInf ⟨_,v⟩
  rintro _ ⟨Y,inst,r,rfl,Q,g,t⟩
  exact (Real.le_sqrt (by norm_num) r.nonnegative).mp
    (Apparatus.six_guess r φ ψ f l Q (compatible _ _ _ _ _ _ g) y t)

theorem event_interval (e : x ≠ z) :
    Real.sqrt (eventCost 1 φ ψ sixBanks 1 x z y 0.0001 1) ∈
      Set.Icc (27.58707:ℝ) 470.67369 := by
  obtain ⟨_,M,h⟩ := six_event φ ψ f l 263 x z y e
  have v := feasible 1 φ ψ sixBanks (nearEvent sixBanks 1 x z y 0.0001 1)
    _ _ M (by simpa [nearEvent,Flag.factor,show (1:ℝ)+2=3 by norm_num] using h.mpr le_rfl)
  refine ⟨?_,(Real.sqrt_le_sqrt (csInf_le (priced _ _ _ _ _) v)).trans event_spread.2⟩
  apply Real.le_sqrt_of_sq_le
  apply le_csInf ⟨_,v⟩
  rintro _ ⟨Y,inst,r,rfl,Q,g,t⟩
  exact (Real.le_sqrt (by norm_num) r.nonnegative).mp
    (Apparatus.six_event r φ ψ f l Q (compatible _ _ _ _ _ _ g) 0 x z y e
      (by simpa [nearEvent,Flag.factor,show (1:ℝ)+2=3 by norm_num] using t))

end ClockNetwork.Grouped
