import TorusGravitonSurveyBase
import TorusGravitonBias

/-! # Uniform drift recovery on compact surveys of nonzero scales -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Filter
open scoped Topology
open Real (exp)

theorem scale_of_rate {k : ℝ} (hk : k ≠ 0) : scale 0 (-4/k) = k := by
  rw [scale, neg_zero, Real.exp_zero, mul_one, div_eq_iff (div_ne_zero (by norm_num) hk)]
  field_simp

theorem rate_of_scale {k : ℝ} (hk : k ≠ 0) : launchRate 0 (-4/k) = k⁻¹ := by
  rw [launchRate, scale_of_rate hk]

/-- The same index suffices for every launch with the given time, rate and lag bounds. -/
private theorem bounded_drift (a R L : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c t : ℝ, c ≠ 0 → |t| ≤ a → |launchRate 0 c| ≤ R →
      spanLag 0 c a ≤ L → |(1-exp (-t)) * phaseSignal 0 c n t - drift 0 c t| < ε := by
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^5) atTop atTop :=
    (tendsto_pow_atTop (by decide : 5 ≠ 0)).comp tendsto_natCast_atTop_atTop
  have hlag : Tendsto (fun n : ℕ => 2*L/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₁ : Tendsto (fun n : ℕ => 4*R^2 / (n:ℝ)^5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  have h₂ : Tendsto (fun n : ℕ => (L^2 + 4*Real.pi) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb := (h₁.const_mul (1+exp a)).add (h₂.const_mul (R^2/4))
  simp only [mul_zero, zero_add] at hb
  filter_upwards [eventually_gt_atTop 0, hpow.eventually (eventually_ge_atTop R),
    hlag.eventually (gt_mem_nhds Real.pi_pos), hb.eventually (gt_mem_nhds he)]
    with n hn hr hπ hε c t hc ht hR hL
  have hl : 2*spanLag 0 c a/(n:ℝ) ≤ 2*L/(n:ℝ) := by gcongr
  refine (phase_bias hc ht hn (hR.trans hr) (hl.trans hπ.le)).trans_lt
    (lt_of_le_of_lt ?_ hε)
  have hl₀ : 0 ≤ spanLag 0 c a := by unfold spanLag; positivity
  rw [phaseBias, ← sq_abs (launchRate 0 c)]
  gcongr

/-- Uniformity also holds across both signs of the scale and at zero elapsed time. -/
theorem compact_drift {K : Set Edge.Parameters} (hK : IsCompact K)
    (hn : ∀ p ∈ K, p.1 ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ p ∈ K,
      |(1-Real.exp (-p.2.2)) * phaseSignal 0 (-4/p.1) n p.2.2 -
        drift 0 (-4/p.1) p.2.2| < ε := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (f := fun p => p.2.2)
    continuous_snd.snd.continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fun p => p.1)
    continuous_fst.continuousOn
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := fun p => p.1⁻¹)
    (continuous_fst.continuousOn.inv₀ hn)
  simp only [Real.norm_eq_abs] at ha hB hR
  filter_upwards [bounded_drift a R (2*B*(1+exp a)) he] with n h p hp
  have hk := hn p hp
  refine h _ _ (div_ne_zero (by norm_num) hk) (ha p hp) ?_ ?_
  · rw [rate_of_scale hk]
    exact hR p hp
  · rw [spanLag, scale_of_rate hk]
    gcongr
    exact hB p hp

#print axioms scale_of_rate
#print axioms rate_of_scale
#print axioms compact_drift

end ADM.Quantum.Osgood.Pair.Survey
