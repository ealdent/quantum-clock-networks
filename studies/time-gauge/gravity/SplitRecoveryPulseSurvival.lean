import SplitRecoveryPulseRate

/-! # Phase-insensitive obstruction for a single survival probability -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ} {e : ℕ → ℝ}

variable {v : H}

private theorem interval_estimate {m M S R T : ℝ}
    (hm : 0 < m) (hs : 0 < S) (hT : 1 + 8*M^2/m ≤ T*S)
    (hi : S * (T * (m^2 / 2)) ≤ 2*m*M^2 + S * ((m^2 + 8*M^4) * R)) :
    m^2 / (4*(m^2 + 8*M^4)) * T ≤ R := by
  have hd : 8*M^2 ≤ T*S*m := (div_le_iff₀ hm).mp (by linarith)
  have hb : 2*m*M^2 ≤ S*(T*(m^2/4)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hd hm.le]
  have hh : S*(T*(m^2/4)) ≤ S*((m^2+8*M^4)*R) := by linarith only [hi,hb]
  have hg := le_of_mul_le_mul_left hh hs
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hg]

/-- One gap and delay apply simultaneously to all normalized pulse solutions, all
real energy shifts and every sufficiently long moving interval at each cutoff. -/
theorem Moments.survival_gap (h : Moments (rescale s A) V) (hJ : Realizes J)
    (ha : Wave.Converges A B) (hs : Tendsto s atTop atTop) (hv : ‖v‖ = 1) :
    ∃ δ > 0, ∃ D > 0, ∀ᶠ j in atTop, ∀ (e : ℕ → ℝ) (ψ : ℕ → ℝ → H),
      Pulse J A (fun k => e k) ψ → (∀ t, ‖ψ j t‖ = 1) →
      ∀ a b : ℝ, a ≤ b → D ≤ (b-a) * s j →
        δ * (b-a) ≤ ∫ t in a..b, loss v (ψ j t) := by
  obtain ⟨u,M,m,hm,hu,hw⟩ := h.rate_witness hJ (centered_rescale ha hs) hv
  refine ⟨m^2 / (4*(m^2 + 8*M^4)),by positivity,1+8*M^2/m,by positivity,?_⟩
  filter_upwards [hw,hs.eventually (eventually_gt_atTop 0)] with j hj hj' E F hp hn a b hab hT
  exact interval_estimate hm hj' hT (hp.interval_loss hJ hj' hv hn u hu hj.1 hj.2.1 hm hj.2.2 hab)

/-- Even almost-everywhere convergence of a single squared overlap is impossible
when its proposed right limit at the start of the interval equals one. -/
theorem Pulse.no_survival (hp : Pulse J A (fun j => e j) ψ)
    (hJ : Realizes J) (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hv : ‖v‖ = 1) (hn : ∀ j t, ‖ψ j t‖ = 1)
    {a b : ℝ} (hab : a < b) {P : ℝ → ℝ} (hP : Tendsto P (𝓝[>] a) (𝓝 1)) :
    ¬ (∀ᵐ t : ℝ, t ∈ Ioo a b → Tendsto (fun j => ‖⟪v,ψ j t⟫_ℂ‖^2) atTop (𝓝 (P t))) := by
  intro hl
  obtain ⟨δ,hδ,D,_,hu⟩ := h.survival_gap hJ ha hs hv
  have he : ∀ᶠ t in 𝓝[>] a, ‖1 - P t‖ < δ/2 := by
    have hh := (hP.const_sub 1).norm
    rw [sub_self,norm_zero] at hh
    exact hh.eventually_lt_const (half_pos hδ)
  obtain ⟨k,hk,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (inter_mem (Ioo_mem_nhdsGT hab) he)
  obtain ⟨c,hac,hck⟩ := exists_between (show a < k from hk)
  obtain ⟨d,hcd,hdk⟩ := exists_between hck
  have hc := (hsub (show c ∈ Ioo a k from ⟨hac,hck⟩)).1
  have hd := (hsub (show d ∈ Ioo a k from ⟨hac.trans hcd,hdk⟩)).1
  have hnorm (j : ℕ) (t : ℝ) : ‖loss v (ψ j t)‖ ≤ 1 := by
    have hz : 0 ≤ loss v (ψ j t) := by rw [loss_formula hv (hn j t)]; exact sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg hz,loss]
    exact sub_le_self _ (sq_nonneg _)
  have hlim : Tendsto (fun j => ∫ t in c..d, loss v (ψ j t)) atTop
      (𝓝 (∫ t in c..d, 1-P t)) := by
    refine integral_limit (fun j => (loss_continuous v).comp (hp.continuous j))
      hnorm ?_ hc hd hcd.le
    filter_upwards [hl] with t ht htab
    exact (ht htab).const_sub 1
  have hsmall : (∫ t in c..d, 1-P t) < δ * (d-c) := by
    have hq : ‖∫ t in c..d, 1-P t‖ ≤ δ/2 * |d-c| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hcd.le] at ht
      exact ((hsub (show t ∈ Ioo a k from ⟨hac.trans ht.1,ht.2.trans_lt hdk⟩)).2).le
    rw [abs_of_pos (sub_pos.mpr hcd)] at hq
    exact ((le_abs_self _).trans hq).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hδ) (sub_pos.mpr hcd))
  have hwidth := (hs.const_mul_atTop (sub_pos.mpr hcd)).eventually (eventually_ge_atTop D)
  obtain ⟨j,hj,hj',hj''⟩ := (hu.and (hwidth.and (hlim.eventually_lt_const hsmall))).exists
  exact (not_le.mpr hj'') (hj e ψ hp (hn j) c d hcd.le hj')

#print axioms Moments.survival_gap
#print axioms Pulse.no_survival
end ADM.SplitWick.Recovery
