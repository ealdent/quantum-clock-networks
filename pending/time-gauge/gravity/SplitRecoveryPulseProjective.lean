import SplitRecoveryPulseSurvival

/-! # Projective dynamics on arbitrary open intervals -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ} {e : ℕ → ℝ}


variable {v : H}

/-- A single fidelity tending to one forces convergence of every fixed transition probability. -/
theorem transition_of_fidelity {x : ℕ → H} {w : H} (hw : ‖w‖ = 1)
    (hx : ∀ j, ‖x j‖ = 1)
    (hh : Tendsto (fun j => ‖⟪w,x j⟫_ℂ‖^2) atTop (𝓝 1)) (v : H) :
    Tendsto (fun j => ‖⟪v,x j⟫_ℂ‖^2) atTop (𝓝 (‖⟪v,w⟫_ℂ‖^2)) := by
  let y := fun j => ⟪w,x j⟫_ℂ • w
  have h₁ : Tendsto (fun j => ‖x j - y j‖) atTop (𝓝 0) := by
    have he : Tendsto (fun j => ‖x j - y j‖^2) atTop (𝓝 0) := by
      have hl := hh.const_sub 1
      rw [sub_self] at hl
      apply hl.congr'
      filter_upwards with j
      exact loss_formula hw (hx j)
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt
  have h₂ : Tendsto (fun j => ‖⟪v,x j⟫_ℂ‖ - ‖⟪v,y j⟫_ℂ‖) atTop (𝓝 0) := by
    have hn := h₁.const_mul ‖v‖
    rw [mul_zero] at hn
    refine squeeze_zero_norm (fun j => ?_) hn
    rw [Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [←inner_sub_right]
    exact norm_inner_le_norm _ _
  have h₃ : Tendsto (fun j => ‖⟪v,y j⟫_ℂ‖) atTop (𝓝 ‖⟪v,w⟫_ℂ‖) := by
    simpa only [y,inner_smul_right,norm_mul,Real.sqrt_sq (norm_nonneg _),Real.sqrt_one,one_mul]
      using hh.sqrt.mul_const ‖⟪v,w⟫_ℂ‖
  simpa only [sub_add_cancel,zero_add] using (h₂.add h₃).pow 2

/-- It suffices to assume right continuity of a single transition probability at
one interior reference time. The proposed trajectory may have arbitrary phases. -/
theorem Pulse.no_projective (hp : Pulse J A (fun j => e j) ψ)
    (hJ : Realizes J) (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hn : ∀ j t, ‖ψ j t‖ = 1)
    {a b c : ℝ} (hc : c ∈ Ioo a b) {L : ℝ → H}
    (hL : ∀ t ∈ Ioo a b, ‖L t‖ = 1)
    (hP : Tendsto (fun t => ‖⟪L c,L t⟫_ℂ‖^2) (𝓝[>] c) (𝓝 1)) :
    ¬ (∀ᵐ t : ℝ, t ∈ Ioo a b → Tendsto (fun j => ‖⟪L t,ψ j t⟫_ℂ‖^2) atTop (𝓝 1)) := by
  intro hf
  apply hp.no_survival hJ ha h hs (hL c hc) hn hc.2 hP
  filter_upwards [hf] with t ht htc
  have htab : t ∈ Ioo a b := ⟨hc.1.trans htc.1,htc.2⟩
  exact transition_of_fidelity (hL t htab) (fun j => hn j t) (ht htab) (L c)

/-- In every window of length D/s_j some time has a fixed loss of fidelity. -/
theorem Moments.fast_loss (h : Moments (rescale s A) V) (hJ : Realizes J)
    (ha : Wave.Converges A B) (hs : Tendsto s atTop atTop) (hv : ‖v‖ = 1) :
    ∃ δ > 0, ∃ D > 0, ∀ᶠ j in atTop, ∀ (e : ℕ → ℝ) (ψ : ℕ → ℝ → H),
      Pulse J A (fun k => e k) ψ → (∀ t, ‖ψ j t‖ = 1) →
      ∀ a : ℝ, ∃ t ∈ Ioo a (a + D/s j), ‖⟪v,ψ j t⟫_ℂ‖^2 ≤ 1 - δ := by
  obtain ⟨δ,hδ,D,hD,hu⟩ := h.survival_gap hJ ha hs hv
  refine ⟨δ/2,half_pos hδ,D,hD,?_⟩
  filter_upwards [hu,hs.eventually (eventually_gt_atTop 0)] with j hj hj' E F hp hn a
  let b := a + D/s j
  have hb : a < b := lt_add_of_pos_right _ (div_pos hD hj')
  have hw : D ≤ (b-a) * s j := by rw [show b-a = D/s j by simp [b], div_mul_cancel₀ _ hj'.ne']
  have hg := hj E F hp hn a b hb.le hw
  by_contra! he
  have hi : (∫ t in a..b, loss v (F j t)) ≤ ∫ _ in a..b, δ/2 := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hb.le
      (((loss_continuous v).comp (hp.continuous j)).intervalIntegrable a b)
      intervalIntegrable_const ?_
    intro t ht
    rw [loss]
    linarith only [he t ht]
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hi
  exact (not_le.mpr (mul_lt_mul_of_pos_right (half_lt_self hδ) (sub_pos.mpr hb))) (hg.trans hi)

#print axioms transition_of_fidelity
#print axioms Pulse.no_projective
#print axioms Moments.fast_loss
end ADM.SplitWick.Recovery
