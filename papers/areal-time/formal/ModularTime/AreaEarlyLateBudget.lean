import ModularTime.AreaEarlyWaveBudget
import Mathlib.Analysis.Normed.Group.Tannery

/-! Late-time characterization of entire weighted budgets.
The common bound is summable even for entangled physical inputs. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology Cov WKB
set_option maxHeartbeats 1400000

variable {p t : ℝ}

theorem late_mode (w : Waves) (n : ℕ) :
    Tendsto (fun t => excitation w t n) atTop (𝓝 (conserved w n)) := by
  rw [conserved,ground_rescale]
  exact future_cost (w n) one_pos

theorem transported_zero : Tendsto transported.excess atTop (𝓝 0) := by
  have h := ground_gap_high.div_atTop (tendsto_pow_atTop (show 6 ≠ (0:ℕ) by decide))
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact mul_div_cancel_left₀ _ (pow_pos hx 6).ne'

theorem late_majorant (w : Waves) :
    ∀ᶠ t in atTop, ∀ n, excitation w t n ≤ 4*conserved w n+2*groundCost 1 n := by
  filter_upwards [eventually_ge_atTop (1:ℝ),transported_zero.eventually
    (ge_mem_nhds zero_lt_one)] with t ht hc
  have hp := zero_lt_one.trans_le ht
  intro n
  have hh : groundCost t n ≤ 1 := (gap_decreases (mem_Ioi.mpr hp)
    (mem_Ioi.mpr (product_pos hp n)) (le_mul_of_one_le_left hp.le (by simp))).trans hc
  have hm : groundCost t n ≤ groundCost 1 n :=
    gap_decreases (mem_Ioi.mpr (product_pos one_pos n)) (mem_Ioi.mpr (product_pos hp n))
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have he : (instantState t n).loss (groundState t n) = groundCost t n :=
    instantaneous_cost transported _
  have ha := transfer (A:=instantState t n) (B:=groundState t n)
    (instantaneous_ground _ _) (transported_ground (product_pos hp n))
    (show (waveState w t n).phys from physical (w n) hp) (he.le.trans hh)
  rw [excitation_at,conserved_at w hp,he] at ha
  exact ha.trans (by gcongr)

def budgetSum (p : ℝ) (f : ℕ → ℝ) := ∑' n, (tick n)^(-p)*f n

theorem late_total {w : Waves} (hp : p < 5) (hw : budget p (conserved w))
    (b : ℝ → ℕ → ℝ) (hb : ∀ n, Tendsto (fun t => b t n) atTop (𝓝 1))
    (hd : ∀ᶠ t in atTop, ∀ n, |b t n| ≤ 2) :
    Tendsto (fun t => budgetSum p (fun n => b t n*excitation w t n)) atTop
      (𝓝 (budgetSum p (conserved w))) := by
  have hg := (ground_budget one_pos).mpr hp
  unfold budget at hw hg
  unfold budgetSum
  apply tendsto_tsum_of_dominated_convergence
    ((hw.mul_left (8:ℝ)).add (hg.mul_left (4:ℝ)))
  · intro n
    simpa only [one_mul] using ((hb n).mul (late_mode w n)).const_mul ((tick n)^(-p))
  filter_upwards [eventually_gt_atTop (0:ℝ),late_majorant w,hd] with t ht ha he
  intro n
  have h0 := (rpow_pos_of_pos (tick_pos n) (-p)).le
  have hn : 0 ≤ excitation w t n := (w n).nonnegative ht
  rw [norm_eq_abs,abs_mul,abs_of_nonneg h0,abs_mul,abs_of_nonneg hn]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (he n) (ha n) hn (by norm_num)) h0).trans_eq
  ring

theorem late_budget {w : Waves} (hp : p < 5) (hw : budget p (conserved w)) :
    Tendsto (fun t => budgetSum p (excitation w t)) atTop
      (𝓝 (budgetSum p (conserved w))) := by
  simpa only [one_mul] using late_total hp hw (fun _ _ => 1)
    (fun _ => tendsto_const_nhds) (Eventually.of_forall fun _ _ => by norm_num)

end ModularTime.Gowdy.Early
