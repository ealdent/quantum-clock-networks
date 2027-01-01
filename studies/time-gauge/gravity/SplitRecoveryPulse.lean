import SplitRecoveryPulseGroup
import SplitRecoveryPulseProjective

/-! # No unitary dynamics in the original time variable, even up to phases -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s e : ℕ → ℝ} {U : ℕ → ℝ → Slice.Pair.Op H}


variable {v : H} {W : ℝ → Slice.Pair.Op H}
omit [CompleteSpace H]

private theorem right_transition {L : ℝ → H} {a : ℝ} (hc : ContinuousAt L a)
    (hn : ‖L a‖ = 1) :
    Tendsto (fun t => ‖⟪L a,L t⟫_ℂ‖^2) (𝓝[>] a) (𝓝 1) := by
  have he : ‖⟪L a,L a⟫_ℂ‖^2 = 1 := by rw [inner_self_eq_norm_sq_to_K,hn]; simp
  rw [←he]
  exact ((continuousAt_const.inner (𝕜:=ℂ) hc).norm.pow 2).continuousWithinAt

/-- Convergence of the survival probability alone to that of a unitary evolution
is impossible on every positive time interval starting at zero. -/
theorem Generates.no_survival_limit (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hv : ‖v‖ = 1)
    (hw : Slice.GroupLaw W) {T : ℝ} (hT : 0 < T) :
    ¬ (∀ᵐ t : ℝ, t ∈ Ioo 0 T → Tendsto (fun j => ‖⟪v,U j t v⟫_ℂ‖^2) atTop
        (𝓝 (‖⟪v,W t v⟫_ℂ‖^2))) := by
  have hc : Continuous (fun t => W t v) :=
    hw.joint.comp (continuous_id.prodMk continuous_const)
  have hh := right_transition (hc.continuousAt (x:=0)) ((unitary_norm hw 0 v).trans hv)
  simp only [hw.zero,ContinuousLinearMap.one_apply] at hh
  exact (hu.pulse fun _ => v).no_survival hJ ha h hs hv
    (fun j t => (unitary_norm (hu.law j) t v).trans hv) hT hh

/-- On any open interval the measured orbit cannot converge to a continuous
trajectory of unit rays. The initial states may vary arbitrarily with cutoff. -/
theorem Generates.no_projective_limit (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) {x : ℕ → H} (hx : ∀ j, ‖x j‖ = 1)
    {a b : ℝ} (hab : a < b) {L : ℝ → H}
    (hn : ∀ t ∈ Ioo a b, ‖L t‖ = 1) (hc : ContinuousOn L (Ioo a b)) :
    ¬ (∀ᵐ t : ℝ, t ∈ Ioo a b → Tendsto (fun j => ‖⟪L t,U j t (x j)⟫_ℂ‖^2) atTop
        (𝓝 1)) := by
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have ht : c ∈ Ioo a b := ⟨hac,hcb⟩
  exact (hu.pulse x).no_projective hJ ha h hs
    (fun j t => (unitary_norm (hu.law j) t (x j)).trans (hx j)) ht hn
    (right_transition (hc.continuousAt (isOpen_Ioo.mem_nhds ht)) (hn c ht))

/-- A cutoff-independent probability loss occurs before D/s_j. -/
theorem Generates.fast_survival_loss (hu : Generates J A e U) (hJ : Realizes J)
    (ha : Wave.Converges A B) (h : Moments (rescale s A) V)
    (hs : Tendsto s atTop atTop) (hv : ‖v‖ = 1) :
    ∃ δ > 0, ∃ D > 0, ∀ᶠ j in atTop, ∃ t ∈ Ioo 0 (D/s j), ‖⟪v,U j t v⟫_ℂ‖^2 ≤ 1 - δ := by
  obtain ⟨δ,hδ,D,hD,hh⟩ := h.fast_loss hJ ha hs hv
  refine ⟨δ,hδ,D,hD,?_⟩
  filter_upwards [hh] with j hj
  simpa only [zero_add] using hj e _ (hu.pulse fun _ => v)
    (fun t => (unitary_norm (hu.law j) t v).trans hv) 0

#print axioms Generates.no_survival_limit
#print axioms Generates.no_projective_limit
#print axioms Generates.fast_survival_loss
end ADM.SplitWick.Recovery
