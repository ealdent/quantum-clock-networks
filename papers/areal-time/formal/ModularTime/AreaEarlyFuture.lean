import ModularTime.AreaEarlyFluctuation

/-! The late-time instantaneous excess of any moment trajectory exists.
It is exactly the conserved cost. This also characterizes the reference by
a vanishing instantaneous excess on any cofinal sequence. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Filter Topology Cov WKB
set_option maxHeartbeats 1350000

variable {h z : ℝ}

def instantaneous (h z : ℝ) := ref (rate h z) 0

theorem instantaneous_ground (h z : ℝ) : (instantaneous h z).ground :=
  ref_ground (rate_pos _ _) _

theorem instantaneous_cost (m : Moments h) (z : ℝ) :
    (instantaneous h z).loss (moment m z) = m.excess z := by
  rw [instantaneous,ref_loss (rate_pos _ _)]
  simp [Moments.excess,Moments.load,moment]

theorem rate_high (h : ℝ) : Tendsto (rate h) atTop (𝓝 1) := by
  have ht := (((tendsto_id (α:=ℝ)).const_div_atTop h).pow 2).div_const 4
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,sqrt_one] using
    (ht.const_add 1).sqrt

theorem pos_high : Tendsto posPower atTop (𝓝 1) :=
  power_high_limit.comp tendsto_log_atTop

theorem mom_high : Tendsto momPower atTop (𝓝 1) := by
  have hh := (slope_high_limit.div_atTop (tendsto_id (α:=ℝ)))
  have hd : Tendsto rawSlope atTop (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_div_cancel_left₀ _ hx.ne'
  have hq : Tendsto (q 1) atTop (𝓝 1) := by
    simpa only [rate_sq,one_pow] using (rate_high 1).pow 2
  simpa only [mul_one,add_zero] using (hq.mul pos_high).add
    ((hd.sub (raw_cross_high.comp tendsto_log_atTop)).div_atTop tendsto_id)

theorem orbit_future (hh : 0 < h) :
    Tendsto (fun z => (orbit hh z).loss (instantaneous h z)) atTop (𝓝 0) := by
  have ht : Tendsto (fun z => z/h) atTop atTop := by
    simpa only [id_eq,div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hh)
  have hp := (rate_high h).mul (pos_high.comp ht)
  have hq := (mom_high.comp ht).div (rate_high h) one_ne_zero
  have he := (hp.add hq).sub_const 2
  norm_num at he
  refine he.congr' (Eventually.of_forall (fun z => ?_))
  dsimp only [loss]
  rw [Cov.symm]
  simp [form,orbit,instantaneous,ref,transportedAt,moment,div_eq_mul_inv,mul_comm]

theorem future_cost (m : Moments h) (hz : 0 < z) :
    Tendsto m.excess atTop (𝓝 ((orbit m.hp z).loss (moment m z))) := by
  let e := (orbit m.hp z).loss (moment m z)
  have hc := orbit_future m.hp
  have hb := (hc.const_mul (e+2)).add (hc.sqrt.const_mul (√(e*(e+4))))
  simp only [mul_zero,sqrt_zero,add_zero] at hb
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hb
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hd := late_bound (orbit_ground m.hp hx) (instantaneous_ground h x) (physical m hx)
  have he : (orbit m.hp x).loss (moment m x) = e :=
    pair_conserved (transportedAt m.hp) m hx hz
  rw [instantaneous_cost,he] at hd
  exact hd

theorem unique_future {m : Moments h} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hv : Tendsto (fun n => m.excess (t n)) atTop (𝓝 0)) (hz : 0 < z) :
    orbit m.hp z = moment m z :=
  zero_loss_physical (orbit_ground m.hp hz) (physical m hz)
    (tendsto_nhds_unique ((future_cost m hz).comp ht) hv)

end ModularTime.Gowdy.Early
