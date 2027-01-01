import TorusGravitonWedgeRows

/-! # Effective uniform dephasing on the deterministic set of sites -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {n : ℕ} {l δ L ε : ℝ}

theorem wedge_cos_bound (hp : 0 < n) (hd : 0 < δ) (hl : δ ≤ |l|) (hL : |l| ≤ L)
    (hn : 2*L/(n:ℝ) ≤ Real.pi) (θ : ℝ) :
    |((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.cos (l*siteFreq i+θ)| ≤
      (L+4*Real.pi/δ) / n := by
  have hr : 0 < (n:ℝ) := by exact_mod_cast hp
  rw [wedge_sum,wedge_card,Nat.cast_pow,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)^12)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun u hu => Wedge.row_bound hu hd hl hL hn θ)) (by positivity)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Wedge.card_rows,Nat.cast_pow]
  exact le_of_eq (by field_simp)

theorem wedge_shift (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, δ ≤ |l| → |l| ≤ L → ∀ θ : ℝ,
      |((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.cos (l*siteFreq i+θ)| < ε := by
  have hL : Tendsto (fun n : ℕ => 2*L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he' : Tendsto (fun n : ℕ => (L+4*Real.pi/δ)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,hL.eventually (gt_mem_nhds Real.pi_pos),
    he'.eventually (gt_mem_nhds he)] with n hp h b l hl hu θ
  exact (wedge_cos_bound hp hd hl hu h.le θ).trans_lt b

theorem wedge_cos (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, δ ≤ |l| → |l| ≤ L →
      |((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.cos (l*siteFreq i)| < ε := by
  filter_upwards [wedge_shift (L:=L) hd he] with n h l hl hu
  simpa only [add_zero] using h l hl hu 0

theorem wedge_sin (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℝ, δ ≤ |l| → |l| ≤ L →
      |((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.sin (l*siteFreq i)| < ε := by
  filter_upwards [wedge_shift (L:=L) hd he] with n h l hl hu
  simpa only [←sub_eq_add_neg,Real.cos_sub_pi_div_two] using h l hl hu (-(Real.pi/2))

theorem wedge_cos_uniform (hd : 0 < δ) (L : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (l : ℝ) =>
      ((wedge n).card:ℝ)⁻¹ * ∑ i ∈ wedge n, Real.cos (l*siteFreq i)) (fun _ => 0)
      atTop {l | δ ≤ |l| ∧ |l| ≤ L} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [wedge_cos (L:=L) hd he] with n h l hl
  rw [Real.dist_eq,zero_sub,abs_neg]
  exact h l hl.1 hl.2

#print axioms wedge_cos_bound
#print axioms wedge_shift
#print axioms wedge_cos
#print axioms wedge_sin
#print axioms wedge_cos_uniform

end ADM.Quantum.Osgood.Pair
