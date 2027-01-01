import TorusPacketGaussian

/-! # Orbit localization of the exact projected coherent state -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


variable {α : Labels} {U : Set Labels}

theorem centered_cylinder (hu : U ∈ 𝓝 α) :
    ∃ S : Finset Site, Fits (α ∘ embed S) U := by
  rw [nhds_pi] at hu
  obtain ⟨J,V,hv,hsub⟩ := Filter.mem_pi'.mp hu
  obtain ⟨S,hS⟩ := (Active.covers J).exists
  have hball (i : AllMode) : ∀ᶠ r : ℝ in 𝓝[>] 0, Metric.ball (α i) r ⊆ V i := by
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hv i)
    filter_upwards [Ioc_mem_nhdsGT hδ] with r hr using (Metric.ball_subset_ball hr.2).trans hb
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hb⟩ := (he.and ((eventually_all_finset J).mpr fun i _ => hball i)).exists
  refine ⟨S,r,hr,?_⟩
  intro y hy
  apply hsub
  intro i hi
  obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp (hS hi)
  apply hb _ hi
  rw [Metric.mem_ball,dist_comm,dist_eq_norm]
  exact (pi_norm_lt_iff hr).mp hy k

namespace Fixed

theorem exponential {a C : ℝ} (hC : 0 < C) (ha : 0 < a) {p : ℝ → ℝ}
    (hp : ∀ h, 0 < p h)
    (hl : Tendsto (fun h => h * Real.log (p h)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (p h)⁻¹ * (Real.exp (-a/h) * C) ≤
      Real.exp (-(a/2)/h) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := (hid.mul_const (Real.log C)).sub hl
  rw [zero_mul,zero_sub,neg_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (half_pos ha))] with h hh hx
  have hpos : 0 < h := hh
  apply (Real.log_le_log_iff (mul_pos (inv_pos.mpr (hp h))
    (mul_pos (Real.exp_pos _) hC)) (Real.exp_pos _)).mp
  rw [Real.log_mul (inv_pos.mpr (hp h)).ne' (mul_pos (Real.exp_pos _) hC).ne',
    Real.log_inv,Real.log_mul (Real.exp_pos _).ne' hC.ne',Real.log_exp,Real.log_exp]
  apply (mul_le_mul_iff_right₀ hpos).mp
  rw [mul_add,mul_add,mul_div_cancel₀ _ hpos.ne',mul_div_cancel₀ _ hpos.ne']
  linarith

/-- Every fixed missed neighborhood has exponentially small invariant event
probability, for the normalized projection of the original coherent state. -/
theorem event_rate (ha : SquareSummable α) (hb : Balanced α) (hu : U ∈ 𝓝 α) :
    ∃ b > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), Controls U h (Real.exp (-b/h)) (packet α ha h) := by
  obtain ⟨S,δ,hδ,he⟩ := centered_cylinder hu
  have hpos : 0 < δ^2/2 := by positivity
  have ht := exponential (show (0:ℝ) < 2 ^ Fintype.card (Mode S) by positivity)
    hpos (success_pos ha) (subexponential ha hb)
  refine ⟨_,half_pos hpos,?_⟩
  filter_upwards [self_mem_nhdsWithin,ht] with h hh hx
  intro f hf hC hi hp hu'
  have hm := success_pos ha h
  refine (Ray.prepared_le f hf hC hi hp (original α ha h)
    (inv_pos.mpr hm).le (inv_mul_cancel₀ hm.ne').ge).trans ?_
  exact le_trans (mul_le_mul_of_nonneg_left (unprojected_event ha hδ he
    (show 0 < h from hh) hf hC hu') (inv_pos.mpr hm).le) hx

theorem localized (ha : SquareSummable α) (hb : Balanced α) :
    Localized α (packet α ha) := by
  refine ⟨fun h _ => packet_unit ha h,?_⟩
  intro U hu η hη
  obtain ⟨b,hb',he⟩ := event_rate ha hb hu
  have ht : Tendsto (fun h : ℝ => Real.exp (-b/h)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def] using
      Real.tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hb'))
  filter_upwards [he,ht.eventually (gt_mem_nhds hη)] with h hh he'
    using hh.mono Subset.rfl (le_of_lt he')

theorem orbit_limit (ha : SquareSummable α) (hb : Balanced α) {f : Labels → ℝ}
    (hc : Continuous f) {C : ℝ} (hf : ∀ y, |f y| ≤ C) :
    Tendsto (fun h => husimi (packet α ha h) h f) (𝓝[>] 0) (𝓝 (orbit f α)) :=
  (localized ha hb).orbit_limit hc hf

#print axioms event_rate
#print axioms localized
#print axioms orbit_limit
end Fixed

end ADM.Quantum.AntiWick.Infinite.Packet
