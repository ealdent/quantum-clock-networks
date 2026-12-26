import Formal.ClockReservoirLimit

/-!
Longer ladders never worsen this particular measurement.
Two adjacent checks therefore determine the first
integer size meeting a target in this family.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable (n : ℕ) [NeZero n]

variable (k m : ℕ) [NeZero k] [NeZero m]
omit [NeZero k] in
theorem rising (g : n ≤ k) : quality n ≤ quality k := by
  have a : step n ≤ step k := by unfold step;gcongr
  have p : 0 ≤ step n := by unfold step;positivity
  have w : scale n ≤ scale k := by unfold scale;gcongr
  have t : matchRate n ≤ matchRate k :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 5)
      (step_positive n) w) _
  exact pow_le_pow_left₀ (range_match n).1 t 2

theorem decreases (g : n ≤ k) : error k m ≤ error n m := by
  have e := rising n k g
  have a : bill (quality k) m ≤ bill (quality n) m := by
    unfold bill; nlinarith only [e,size (m:=m)]
  have j : share (quality n) m ≤ share (quality k) m :=
    one_div_le_one_div_of_le (available _ (quality_iv k).2) a
  exact sub_le_sub_left (mul_le_mul j e (quality_iv n).1
    (share_iv _ (quality_iv k).2).1.le) _

omit [NeZero k] in
theorem first_good (b r : ℝ) (a : 0 ≤ b) (u : r < error k m * b)
    (v : error (k+1) m * b ≤ r) :
    error n m * b ≤ r ↔ k+1 ≤ n := by
  constructor
  · intro t
    by_contra! h
    letI : NeZero k := ⟨by have := NeZero.pos n;omega⟩
    exact (not_le.mpr u) ((mul_le_mul_of_nonneg_right (decreases n k m (by omega)) a).trans t)
  intro t
  exact (mul_le_mul_of_nonneg_right (decreases (k+1) n m t) a).trans v

end ClockNetwork.Reservoir
