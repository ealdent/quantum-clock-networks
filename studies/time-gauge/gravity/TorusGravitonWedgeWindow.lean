import TorusGravitonWedgeAverage

/-! # The zero-phase boundary

Multiplying by the phase coefficient restores a uniform estimate
including zero. For bare cosines the exact mean at zero is one.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {n : ℕ} {l L ε : ℝ}

theorem wedge_cos_weighted_bound (hp : 0 < n) (hL : |l| ≤ L)
    (hn : 2*L/(n:ℝ) ≤ Real.pi) (θ : ℝ) :
    |l * (((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.cos (l*siteFreq i+θ))| ≤
      (L^2+4*Real.pi) / n := by
  have hr : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  by_cases e : l = 0
  · rw [e,zero_mul,abs_zero]
    positivity
  have hu := abs_pos.mpr e
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (wedge_cos_bound hp hu le_rfl hL hn θ) hu.le).trans ?_
  rw [←mul_div_assoc,mul_add,mul_div_cancel₀ _ hu.ne']
  have hi : |l| * L ≤ L^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hL (hu.le.trans hL)
  exact div_le_div_of_nonneg_right (add_le_add hi le_rfl) hr.le

theorem wedge_weighted (L : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, |l| ≤ L → ∀ θ : ℝ,
      |l * (((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.cos (l*siteFreq i+θ))| < ε := by
  have hL : Tendsto (fun n : ℕ => 2*L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he' : Tendsto (fun n : ℕ => (L^2+4*Real.pi)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hL.eventually (gt_mem_nhds Real.pi_pos),
    he'.eventually (gt_mem_nhds he)] with n hp h b l hu θ
  exact (wedge_cos_weighted_bound hp hu h.le θ).trans_lt b

theorem wedge_near_zero (hp : 0 < n) (l : ℝ) :
    |((wedge n).card:ℝ)⁻¹ * (∑ i ∈ wedge n, Real.cos (l*siteFreq i)) - 1| ≤
      4 * (n:ℝ)^5 * |l| := by
  have hc : 0 < ((wedge n).card:ℝ) := by rw [wedge_card]; positivity
  have he : ((wedge n).card:ℝ)⁻¹ * (∑ _i ∈ wedge n, (1:ℝ)) = 1 := by
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using inv_mul_cancel₀ hc.ne'
  rw [←he,←mul_sub,←Finset.sum_sub_distrib,abs_mul,abs_of_pos (inv_pos.mpr hc)]
  have h (i : Site) (hi : i ∈ wedge n) : |Real.cos (l*siteFreq i) - 1| ≤
      4 * (n:ℝ)^5 * |l| := by
    have hu := Wedge.cos_error (l*siteFreq i) 0
    rw [Real.cos_zero,sub_zero,abs_mul,abs_of_pos (siteFreq_pos i),mul_comm |l| (siteFreq i)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (wedge_freq hi).2 (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum h)) (by positivity)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,inv_mul_cancel_left₀ hc.ne']

theorem wedge_cos_zero (hp : 0 < n) :
    ((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.cos (0*siteFreq i) = 1 := by
  have h := wedge_near_zero hp 0
  rw [abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

#print axioms wedge_cos_weighted_bound
#print axioms wedge_weighted
#print axioms wedge_near_zero
#print axioms wedge_cos_zero

end ADM.Quantum.Osgood.Pair
