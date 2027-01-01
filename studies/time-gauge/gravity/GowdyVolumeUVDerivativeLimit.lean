import GowdyVolumeUVFiniteDeriv
import GowdyVolumeUVTailDeriv

/-! # A linear-in-time tail bound permits a strong derivative through the cutoff limit -/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [CompleteSpace E]

theorem common_limit {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → E} {d : ℕ → E}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ᶠ t in l, dist (x t) (d n) < ε) :
    ∃ y : E, Tendsto d atTop (𝓝 y) ∧ Tendsto x l (𝓝 y) := by
  have hc : CauchySeq d := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ (half_pos he))
    refine ⟨N,fun m hm n hn => ?_⟩
    obtain ⟨t,ht,ht'⟩ := ((hN m hm).and (hN n hn)).exists
    rw [dist_comm] at ht
    exact (dist_triangle _ (x t) _).trans_lt
      (by linarith only [ht,ht'])
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,hy,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨n,hn,hn'⟩ := ((h _ (half_pos he)).and
    (Metric.tendsto_nhds.mp hy _ (half_pos he))).exists
  filter_upwards [hn] with t ht
  exact (dist_triangle _ (d n) _).trans_lt (by linarith only [ht,hn'])

theorem pass_derivative [NormedSpace ℝ E] {X : ℕ → ℝ → E} {Y : ℝ → E} {d : ℕ → E}
    {a : ℝ} (hd : ∀ N, HasDerivAt (X N) (d N) a) (ha : ∀ N, X N a = Y a)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ᶠ b in 𝓝 a, ‖X N b - Y b‖ ≤ ε * |b-a|) :
    ∃ y : E, Tendsto d atTop (𝓝 y) ∧ HasDerivAt Y y a := by
  simp_rw [hasDerivAt_iff_tendsto_slope_zero]
  refine common_limit fun ε hp => ?_
  have ht : Tendsto (fun t : ℝ => a+t) (𝓝[≠] 0) (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ) (a := 0)))
  filter_upwards [he _ (half_pos hp)] with N hN
  have hh := Metric.tendsto_nhds.mp (hd N).tendsto_slope_zero _ (half_pos hp)
  filter_upwards [hh,ht.eventually hN,self_mem_nhdsWithin] with t h₀ h₁ hn
  rw [ha] at h₀
  have hl : dist (t⁻¹ • (Y (a+t) - Y a)) (t⁻¹ • (X N (a+t) - Y a)) ≤ ε/2 := by
    rw [dist_eq_norm,← smul_sub,sub_sub_sub_cancel_right,norm_smul,norm_sub_rev,
      Real.norm_eq_abs,abs_inv]
    rw [add_sub_cancel_left] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (abs_nonneg t))
    rw [mul_left_comm,inv_mul_cancel₀ (abs_ne_zero.mpr hn),mul_one] at h₂
    exact h₂
  exact (dist_triangle _ (t⁻¹ • (X N (a+t) - Y a)) _).trans_lt (by linarith only [hl,h₀])

#print axioms common_limit
#print axioms pass_derivative

end ADM.Gowdy.VolumeUVProduct
