import TorusGravitonSurveySamplingPhase

/-! # Uniform coverage of the vacuum signature by the physical sites -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter Set
open scoped Classical Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
open LatticeCharge (Site)
open Real (exp)

theorem spread_cont : Continuous spread := by
  have ht : Continuous Real.tanh := continuous_iff_continuousAt.mpr
    fun x => (Sample.tanh_derivative x).continuousAt
  have hl : Continuous lag :=
    continuous_fst.mul ((Real.continuous_exp.comp continuous_snd.fst.neg).sub
      (Real.continuous_exp.comp continuous_snd.snd.neg))
  exact (continuous_const.mul hl.abs).div
    ((continuous_const.sub (ht.comp continuous_snd.snd).abs).pow 2)
    (fun p => pow_ne_zero _ (sub_pos.mpr (abs_tanh p.2.2)).ne')

/-- A two-term estimate retaining the exact fourth-order carrier and
second-order cluster costs. R bounds the inverse absolute rate parameter. -/
theorem sampling_bound {p : Edge.Parameters} {a R S : ℝ} {n : ℕ}
    {j : Probe} {i : Site} (hi : i ∈ group n j) (hk : p.1 ≠ 0)
    (hx : |p.2.1| ≤ a) (ht : |p.2.2| ≤ a) (hr : |p.1⁻¹| ≤ R)
    (hs : spread p ≤ S) (hn : R ≤ (n:ℝ)^4) :
    ‖disk (p.1 * siteFreq i) p.2.1 p.2.2 - signature (scene n p) j.1‖ ≤
      (3 * exp a + 1) * R / (n:ℝ)^4 + S / (n:ℝ)^2 := by
  have hR := (abs_pos.mpr (inv_ne_zero hk)).trans_le hr
  have hn' := hR.trans_le hn
  have hi' := hn'.trans_le (group_lower hi)
  have hfreq : 1 ≤ |p.1 * siteFreq i| := by
    rw [abs_mul,abs_of_pos hi',← div_le_iff₀' (abs_pos.mpr hk),one_div,← abs_inv]
    exact hr.trans (hn.trans (group_lower hi))
  have h₁ := profile_error_bound hfreq hx ht
  have h₂ := cluster_bound p hi
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ h₂).trans (add_le_add ?_ ?_))
  · rw [abs_mul,abs_of_pos hi',div_mul_eq_div_div,div_eq_mul_inv (3 * exp a + 1),← abs_inv]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) hi'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hn' (group_lower hi))
  · exact div_le_div_of_nonneg_right hs (sq_nonneg _)

/-- The constants depend only on the compact parameter set. All channel
groups and every site in each group satisfy the very same bound. -/
theorem sampling_compact {K : Set Edge.Parameters} (hK : IsCompact K)
    (hk : ∀ p ∈ K, p.1 ≠ 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, ∀ j : Probe, ∀ i ∈ group n j,
        ‖disk (p.1 * siteFreq i) p.2.1 p.2.2 - signature (scene n p) j.1‖ ≤
          A/(n:ℝ)^4 + B/(n:ℝ)^2 := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (f:=fun p => p.2)
    continuous_snd.continuousOn
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f:=fun p => p.1⁻¹)
    (continuous_fst.continuousOn.inv₀ hk)
  obtain ⟨S,hS⟩ := hK.exists_bound_of_continuousOn spread_cont.continuousOn
  simp only [Prod.norm_def,Real.norm_eq_abs] at ha hR hS
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ⟨(3 * exp a + 1) * |R|,|S|,by positivity,abs_nonneg _,?_⟩
  filter_upwards [hpow.eventually (eventually_ge_atTop |R|)] with n hn p hp j i hi
  exact sampling_bound hi (hk p hp) (max_le_iff.mp (ha p hp)).1 (max_le_iff.mp (ha p hp)).2
    ((hR p hp).trans (le_abs_self _)) ((le_abs_self _).trans
      ((hS p hp).trans (le_abs_self _))) hn

theorem sampling {K : Set Edge.Parameters} (hK : IsCompact K)
    (hk : ∀ p ∈ K, p.1 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, ∀ j : Probe, ∀ i ∈ group n j,
      ‖disk (p.1 * siteFreq i) p.2.1 p.2.2 - signature (scene n p) j.1‖ < ε := by
  obtain ⟨A,B,_,_,hb⟩ := sampling_compact hK hk
  have hp (m : ℕ) (hm : m ≠ 0) (D : ℝ) :
      Tendsto (fun n : ℕ => D/(n:ℝ)^m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hm).comp tendsto_natCast_atTop_atTop)
  have hd := (hp 4 (by decide) A).add (hp 2 (by decide) B)
  rw [zero_add] at hd
  filter_upwards [hb,hd.eventually (gt_mem_nhds hε)] with n hn he p hpk j i hi
  exact (hn p hpk j i hi).trans_lt he

#print axioms spread_cont
#print axioms sampling_bound
#print axioms sampling_compact
#print axioms sampling

end ADM.Quantum.Osgood.Pair.Survey
