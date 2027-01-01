import SliceTangentBound

/-! # A uniform lower bound for any local competitor agreeing at launch -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open Pair
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U Z : ℝ → Op E} {V₀ Y : Op E} {t r e : ℝ} {x : X}

/- The same coefficient works for every competitor. Its neighborhood may shrink. -/
omit [CompleteSpace E] in
theorem tangent_contact {F : X → Op E} (hf : ContinuousAt F x) (hx : F x = Z t)
    (hd : HasDerivAt Z V₀ t) (hn : ¬ Commute (Z t) V₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : ℝ → Op E, W t = Z t →
      Dense {y : X | ∀ᶠ s in 𝓝 t, Commute (F y) (W s)} →
        ∀ᶠ s in 𝓝[≠] t, c * |s-t| < ‖Z s - W s‖ := by
  let D := ‖Z t * V₀ - V₀ * Z t‖
  have hp : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hn h))
  let c := D / (4 * (‖Z t‖ + 1))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun W hW hm => ?_⟩
  have h₁ : ContinuousAt (fun y => 2 * ‖F y‖ * c) x :=
    (continuousAt_const.mul hf.norm).mul continuousAt_const
  have h₂ : ContinuousAt (fun y => ‖F y * V₀ - V₀ * F y‖) x :=
    ((hf.mul continuousAt_const).sub (continuousAt_const.mul hf)).norm
  have he : 2 * ‖F x‖ * c < ‖F x * V₀ - V₀ * F x‖ := by
    rw [hx]
    change 2 * ‖Z t‖ * c < D
    rw [show 2 * ‖Z t‖ * c = (2 * ‖Z t‖ * D) / (4 * (‖Z t‖ + 1)) from
      (mul_div_assoc _ _ _).symm,div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg (norm_nonneg (Z t)) hp.le]
  have hl := h₁.eventually_lt h₂ he
  obtain ⟨y,hy,he'⟩ := ((mem_closure_iff_frequently.mp (hm x)).and_eventually hl).exists
  change ∀ᶠ s in 𝓝 t, Commute (F y) (W s) at hy
  have hh := hy.self_of_nhds
  rw [hW] at hh
  filter_upwards [tangent_le hd hh he',hy.filter_mono nhdsWithin_le_nhds] with s hs hs'
  have ht := hs (W s) hs'
  rw [mul_assoc] at ht
  exact lt_of_mul_lt_mul_left ht (by positivity)

#print axioms tangent_contact

end ADM.Slice
