import ModularTime.AreaClipMoments

/-! Positive lower bound on the reading error, allowing a nonzero normal
observation. The input and readout laws can be coupled arbitrarily. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Cutoff
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z y : Ω → ℂ} {ε δ d c B a : ℝ} {k : ℕ}

theorem speed_gap (hz : Measurable z) (hy : Measurable y)
    (hv : ∀ᵐ x ∂μ, ‖z x‖=1) (ht : ∀ᵐ x ∂μ, ‖y x‖=1)
    (hm : ∀ᵐ x ∂μ, ‖z x-y x‖ ≤ δ*c)
    (hd : 0 < d) (hp : 0 < δ) (hw : δ*(c+d) ≤ 1/4)
    (ha : 0 < a)
    (hb : ∫ x, ‖1-y x‖^2 ∂μ ≤ δ^2*B^2)
    (hf : ∀ j : ℕ, k ≤ j → j ≤ 2*k → a*‖∫ x, z x^j ∂μ‖ ≤ 2*√ε) :
    3/(4*9^k) ≤ B^2/d^2+2*√ε/a := by
  let D := (δ*d)^2
  have hD : 0 < D := by unfold D; positivity
  have hi : Integrable (fun x => ‖1-y x‖^2) μ := by
    refine Integrable.of_bound (by fun_prop) ((2:ℝ)^2) ?_
    filter_upwards [ht] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa [hx,one_add_one_eq_two] using norm_sub_le 1 (y x)
  have hs : ∀ᵐ x ∂μ, ‖1-z x‖ ≤ 1/4 ∨ 1 ≤ ‖1-y x‖^2/D := by
    filter_upwards [hm] with x h
    rcases le_total (δ*d) ‖1-y x‖ with h'|h'
    · exact Or.inr ((one_le_div hD).mpr (pow_le_pow_left₀ (by positivity) h' _))
    have hl := norm_sub_le (1-y x) (z x-y x)
    rw [sub_sub_sub_cancel_right] at hl
    exact Or.inl (by linarith only [h,h',hl,hw])
  have hh := moment_gap hz hv (hi.div_const D) (Eventually.of_forall fun _ => by positivity)
      hs (by positivity : 0 ≤ 2*√ε/a)
      (fun j hj hj' => (le_div_iff₀' ha).mpr (hf j hj hj'))
  rw [integral_div] at hh
  have hl : (∫ x, ‖1-y x‖^2 ∂μ)/D ≤ B^2/d^2 := by
    exact (div_le_div_of_nonneg_right hb hD.le).trans_eq
      (show δ^2*B^2/D=B^2/d^2 by unfold D; field_simp)
  apply le_trans _ (add_le_add_right hl _)
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem floor_error (he : 0 ≤ ε) (ha : 0 < a)
    (h : 3/(4*9^k) ≤ B^2/d^2+2*√ε/a) :
    (a/2 * max (3/(4*9^k)-B^2/d^2) 0)^2 ≤ ε := by
  have hm : max (3/(4*9^k)-B^2/d^2) 0 ≤ 2*√ε/a :=
    max_le (by linarith) (by positivity)
  have ht := (le_div_iff₀ ha).mp hm
  have hf : a/2 * max (3/(4*9^k)-B^2/d^2) 0 ≤ √ε := by linarith only [ht]
  exact (pow_le_pow_left₀ (by positivity) hf 2).trans_eq (sq_sqrt he)

end ModularTime.Gowdy.HistoryReader.Cutoff
