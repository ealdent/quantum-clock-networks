import Formal.ClockStair
import Formal.ClockGapLimit

/-!
Harmonic resistance, with explicit logarithmic bounds and the
leading coefficient of the energy multiplier.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle

open Real Filter Topology

theorem increment (x : ℝ) (a : 0 < x) :
    1/(x+1) ≤ log (x+1) - log x ∧ log (x+1) - log x ≤ 1/x := by
  have r : 0 < x+1 := by linarith
  rw [← log_div r.ne' a.ne']
  constructor
  · have h := log_le_sub_one_of_pos (show 0 < x/(x+1) by positivity)
    rw [← inv_div,log_inv,inv_div] at h
    linarith [show 1/(x+1) + x/(x+1) = 1 by field_simp; ring]
  have h := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  exact h.trans (by rw [add_div,div_self a.ne']; linarith)

theorem stair_low {k : ℕ} (p : 0 < k) : 1 + log k ≤ height k := by
  induction k, p using Nat.le_induction with
  | base => simp [height_one]
  | succ k p ih =>
    rw [step p,Nat.cast_succ]
    linarith [(increment k (by exact_mod_cast p)).2]

theorem stair_high {k : ℕ} (p : 0 < k) : height (k+1) ≤ 2 + log k := by
  induction k, p using Nat.le_induction with
  | base => norm_num [step (by decide : 0 < 1),height_one]
  | succ k p ih =>
    rw [step (by omega : 0 < k+1),Nat.cast_succ]
    linarith [(increment k (by exact_mod_cast p)).1]

theorem log_bounds {n : ℕ} (p : 2 < n) :
    log n ≤ height (n-1) ∧ height (n-1) ≤ 2 + log n := by
  have a : 1 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
  have d := (increment (n-1:ℕ) (by linarith)).2
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ n)] at d
  refine ⟨?_,?_⟩
  · linarith [stair_low (by omega : 0 < n-1),one_div_le_one_div_of_le zero_lt_one a]
  have h := stair_high (by omega : 0 < n-2)
  rw [show n-2+1 = n-1 by omega] at h
  exact h.trans (add_le_add_left (log_le_log (by exact_mod_cast (show 0 < n-2 by omega))
    (Nat.cast_le.mpr (Nat.sub_le _ _))) _)

theorem log_limit :
    Tendsto (fun n : ℕ => height (n-1) / log n) atTop (𝓝 1) := by
  have d := (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (2:ℝ)
  have r := d.add_const 1
  rw [zero_add] at r
  refine tendsto_const_nhds.squeeze' r ?_ ?_
  · filter_upwards [eventually_gt_atTop 2] with n h
    have p : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    rw [le_div_iff₀ (log_pos p),one_mul]
    exact (log_bounds h).1
  filter_upwards [eventually_gt_atTop 2] with n h
  have p : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  dsimp only [Function.comp_apply]
  have a := div_le_div_of_nonneg_right (log_bounds h).2 (log_pos p).le
  rwa [add_div,div_self (log_pos p).ne'] at a

def orderScale (n : ℕ) := (n:ℝ)^2 * log n

theorem scale_limit :
    Tendsto (fun n => scale n / orderScale n) atTop (𝓝 (1/2)) := by
  have d := volume_limit.mul log_limit
  rw [mul_one] at d
  refine d.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [scale,orderScale]
  rw [div_mul_div_comm]

end ClockNetwork.Layer
