import ModularTime.AreaEarlyMesh

/-! Convergence on moving grids, including endpoints approaching
zero and cutoffs going to infinity, by a single dominating function. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1450000

variable {f g : ℝ → ℝ} {t : ℕ → ℝ} {N : ℕ → ℕ}

structure Envelope (f g : ℝ → ℝ) : Prop where
  meas : Measurable f
  cont : ∀ x, 0 < x → ContinuousAt f x
  int : IntegrableOn g (Ioi 0)
  bound : ∀ x y, 0 < x → x ≤ y → ‖f y‖ ≤ g x

theorem node_limit (hp : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun k => node (t k) x) atTop (𝓝 x) := by
  have h := ht.const_add x
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun k => (node_near (hp k) hx).1) (fun k => (node_near (hp k) hx).2)

theorem mesh_limit (he : Envelope f g) (hp : ∀ k, 0 < t k)
    (ht : Tendsto t atTop (𝓝 0)) {s : Set ℝ} (hs : MeasurableSet s)
    (hn : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), ∀ᶠ k in atTop, x ≤ (N k:ℝ)*t k ↔ x ∈ s) :
    Tendsto (fun k => sample f (t k) (N k)) atTop (𝓝 (∫ x in Ioi 0 ∩ s, f x)) := by
  simp_rw [← stair_int (hp _)]
  rw [← setIntegral_indicator hs]
  apply tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun k => (stair_meas he.meas (t k) (N k)).aestronglyMeasurable)
    _ he.int
  · filter_upwards [hn,ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hnx hx
    have hx' : 0 < x := hx
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
      apply ((he.cont x hx').tendsto.comp (node_limit hp ht hx')).congr'
      filter_upwards [hnx] with k hk
      rw [stair,indicator_of_mem (mem_Iic.mpr (hk.mpr h))]
      rfl
    rw [indicator_of_notMem h]
    apply tendsto_const_nhds.congr'
    filter_upwards [hnx] with k hk
    rw [stair,indicator_of_notMem (mt (fun p => hk.mp (mem_Iic.mp p)) h)]
  filter_upwards with k
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hb := he.bound x _ hx (node_near (hp k) hx).1
  by_cases h : x ≤ (N k:ℝ)*t k
  · rw [stair,indicator_of_mem (mem_Iic.mpr h)]
    exact hb
  rw [stair,indicator_of_notMem (mt mem_Iic.mp h),norm_zero]
  exact (norm_nonneg _).trans hb

theorem mesh_full (he : Envelope f g) (hp : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hn : Tendsto (fun k => (N k:ℝ)*t k) atTop atTop) :
    Tendsto (fun k => sample f (t k) (N k)) atTop (𝓝 (∫ x in Ioi 0, f x)) := by
  rw [← inter_univ (Ioi (0:ℝ))]
  apply mesh_limit he hp ht MeasurableSet.univ
  filter_upwards with x
  filter_upwards [hn.eventually (eventually_ge_atTop x)] with k hk
  exact iff_of_true hk (mem_univ x)

theorem mesh_finite (he : Envelope f g) (hp : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    {a : ℝ} (hn : Tendsto (fun k => (N k:ℝ)*t k) atTop (𝓝 a)) :
    Tendsto (fun k => sample f (t k) (N k)) atTop (𝓝 (∫ x in Ioc 0 a, f x)) := by
  rw [← Iic_inter_Ioi,inter_comm]
  apply mesh_limit he hp ht measurableSet_Iic
  have hx : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), x ≠ a := by
    rw [ae_iff]
    simp
  filter_upwards [hx] with x hx
  rcases hx.lt_or_gt with h|h
  · filter_upwards [hn.eventually (lt_mem_nhds h)] with k hk
    exact iff_of_true (le_of_lt hk) (mem_Iic.mpr h.le)
  filter_upwards [hn.eventually (gt_mem_nhds h)] with k hk
  exact iff_of_false (not_le.mpr hk) (not_le.mpr h)

end ModularTime.Gowdy.Early
