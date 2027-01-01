import ModularTime.AreaEarlyEnergyCost

/-! Uniform energy law for arbitrary physical marginals, including
families that change as the area changes. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology Cov
set_option maxHeartbeats 1200000

def variationSum (t : ℝ) := ∑' n, fluctuation t n

variable {t E : ℝ} {V : Family}

theorem vacuum_series (ht : 0 < t) : HasSum (vacuumCell t) (vacuumSum t) :=
  (energy_series ht).summable.hasSum

theorem fluctuation_nonneg (ht : 0 < t) (n : ℕ) : 0 ≤ fluctuation t n := by
  have h := transported.nonnegative (product_pos ht n)
  dsimp only [fluctuation]
  positivity

theorem fluctuation_total (ht : 0 < t) :
    HasSum (fluctuation t) (variationSum t) ∧
    variationSum t ≤ 2*allowance t*vacuumSum t := by
  have h (n : ℕ) : fluctuation t n ≤ 2*allowance t*vacuumCell t n := by
    rw [vacuum_cell]
    exact charge_coarse (cost_pos ht n) (transported.nonnegative (product_pos ht n))
      (by positivity) (allowance_dominates ht n)
  have ha := (vacuum_series ht).mul_left (2*allowance t)
  have hi := Summable.of_nonneg_of_le (fluctuation_nonneg ht) h ha.summable
  exact ⟨hi.hasSum,(hi.tsum_le_tsum h ha.summable).trans_eq ha.tsum_eq⟩

theorem energy_precise (ht : 0 < t) (hv : ∀ n, (V n).phys)
    (he : Summable (fee t V)) (hb : (∑' n, fee t V n) ≤ E) :
    Summable (energyCell t V) ∧
    |scaledEnergy t V-vacuumSum t| ≤ allowance t*E+√(variationSum t)*√E :=
  aggregate (allowance_pos ht).le (vacuum_series ht).summable (fluctuation_nonneg ht)
    (fee_nonneg ht hv) (fluctuation_total ht).1 he hb (cell_change ht hv)

theorem energy_uniform (ht : 0 < t) (hv : ∀ n, (V n).phys)
    (he : Summable (fee t V)) (hb : (∑' n, fee t V n) ≤ E) :
    |scaledEnergy t V-vacuumSum t| ≤ allowance t*E+√(2*vacuumSum t*(allowance t*E)) := by
  have hs : 0 ≤ variationSum t := tsum_nonneg (fluctuation_nonneg ht)
  have hE := (tsum_nonneg (fee_nonneg ht hv)).trans hb
  apply (energy_precise ht hv he hb).2.trans
  rw [← Real.sqrt_mul hs]
  exact add_le_add le_rfl (sqrt_le_sqrt
    ((mul_le_mul_of_nonneg_right (fluctuation_total ht).2 hE).trans_eq (by ring)))

theorem allowance_low : Tendsto allowance (𝓝[>] 0) (𝓝 0) := by
  have hx : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa only [zero_mul,add_zero] using surface_low.add (hx.mul scaled_rate_low)

theorem allowance_leading :
    Tendsto (fun t => allowance t/(t*(log t)^2)) (𝓝[>] 0) (𝓝 (1/(2*π))) := by
  have hl := (tendsto_pow_atTop (show 2 ≠ (0:ℕ) by decide)).comp
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero)
  have ha := density_low.add (scaled_rate_low.div_atTop hl)
  rw [add_zero] at ha
  apply ha.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [Function.comp_apply,neg_sq,allowance,surface,frequency]
  rw [← mul_add,mul_div_mul_left _ _ hp.ne',add_div]

theorem uniform_limit (V : ℝ → Family) (E : ℝ → ℝ)
    (hv : ∀ᶠ t in 𝓝[>] 0, ∀ n, (V t n).phys)
    (he : ∀ᶠ t in 𝓝[>] 0, Summable (fee t (V t)))
    (hb : ∀ᶠ t in 𝓝[>] 0, (∑' n, fee t (V t) n) ≤ E t)
    (hE : Tendsto (fun t => allowance t*E t) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => scaledEnergy t (V t)) (𝓝[>] 0) (𝓝 continuum) := by
  have hu := hE.add (((discrete_limit.const_mul 2).mul hE).sqrt)
  simp only [mul_zero,sqrt_zero,add_zero] at hu
  have hh : Tendsto (fun t => scaledEnergy t (V t)-vacuumSum t) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hu
    filter_upwards [self_mem_nhdsWithin,hv,he,hb] with t ht hv' he' hb'
    exact energy_uniform ht hv' he' hb'
  simpa only [sub_add_cancel,zero_add] using hh.add discrete_limit

end ModularTime.Gowdy.Early
