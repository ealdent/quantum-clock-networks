import Formal.ClockCapacityBounds

/-!
Squeeze the dimension between the same eighteenth power at n−1
and n. This limit concerns a specific reference design.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Capacity
open Readout Resonance Register Offset Apparatus

open Compressed Filter Topology

theorem leading {a : ℝ} (h : a ≠ 0) :
    Tendsto (fun n : ℕ => (Fintype.card (Bin n a):ℝ) / (n:ℝ)^18) atTop (𝓝 40230) := by
  have u : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  have t : Tendsto (fun n : ℕ => 40230 * (1 - 1 / (n:ℝ))^18) atTop (𝓝 40230) := by
    simpa using (((tendsto_const_nhds (x:=(1:ℝ))).sub u).pow 18).const_mul 40230
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n m
    haveI : NeZero n := ⟨m.ne'⟩
    have e : 40230*((n:ℝ)-1)^18 ≤ (Fintype.card (Bin n a):ℝ) := by
      have z := Nat.cast_le (α:=ℝ) |>.mpr (sandwich n h).1
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at z
      exact z
    rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp,div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right e (by positivity)
  filter_upwards [eventually_gt_atTop 0] with n m
  haveI : NeZero n := ⟨m.ne'⟩
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (sandwich n h).2

end ClockNetwork.Capacity
