import Formal.ClockReservoirCutoff

/-!
Resolve the 0.0001 score shortfall from the earlier
six-tick lower bounds for the explicit ladder protocol.
The first successful lengths are internal to this family.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

theorem six_guess_threshold :
    error n 6 * (Flag.optimum 6 1 1 - 1/6) ≤ 0.0001 ↔ 393 ≤ n := by
  obtain ⟨_,p,q⟩ := Flag.six_rates
  apply first_good n 392 6 _ _ (by linarith only [p])
  · norm_num [error,signal,quality,matchRate,step,share,bill]
    linarith only [p]
  norm_num [error,signal,quality,matchRate,step,share,bill]
  linarith only [q]

theorem six_event_threshold :
    error n 2 * (Real.sqrt 3/5) ≤ 0.0001 ↔ 263 ≤ n := by
  have p : 1.732 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have q : Real.sqrt 3 ≤ 1.733 := (Real.sqrt_le_iff).mpr (by norm_num)
  apply first_good n 262 2 _ _ (by positivity)
  · norm_num [error,signal,quality,matchRate,step,share,bill]
    linarith only [p]
  norm_num [error,signal,quality,matchRate,step,share,bill]
  linarith only [q]

theorem six_guess_variance :
    5544.14 ≤ spread 393 ∧ spread 393 ≤ 5544.15 := by
  norm_num [spread,matchRate,step]

theorem six_event_variance :
    2489.14 ≤ spread 263 ∧ spread 263 ≤ 2489.15 := by
  norm_num [spread,matchRate,step]

end ClockNetwork.Reservoir
