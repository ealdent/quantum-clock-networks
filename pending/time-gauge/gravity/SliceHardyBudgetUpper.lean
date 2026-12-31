import SliceHardyBudgetOrbit

/-! # One fixed preparation up to dilation for all durations and all launches -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000
open Quantum.TorusAtlas (Atlas)
open Quantum.Motion (Launch)
variable {δ T : ℝ}

/-- A single preparation satisfies the relative rate inequality for every admissible
launch of duration T. The binary effect may depend on the launch. -/
def Tracks (δ T : ℝ) (x : Space) : Prop :=
  ∀ {s c a ε p : ℝ} {u : Atlas s c} {j : Fin 5} {γ : ℝ → Quantum.TorusAtlas.State}
    (q : Launch u a j p T ε γ), ∀ r t : ℝ, |r| ≤ T/4 → |t| ≤ T/4 → r ≤ t →
    (1-δ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
      Family.probability q (embed x) t - Family.probability q (embed x) r

/-- Neither the launch, its initial speed, nor its duration enters the template. -/
theorem budget_template (hδ : 0 < δ) :
    ∃ (N : ℕ) (x : ↥(GroupLaw.domain flow)), ‖x.val‖ = 1 ∧ InBand N x.val ∧
      ∀ (T : ℝ) (hT : 0 < T), Tracks δ T (resize hT x.val) := by
  obtain ⟨ξ,hξ,hs⟩ := Shift.exists_localized (show -((1:ℝ)/8) < 1/8 by norm_num)
  have hd := div_pos hδ rateFactor_pos
  obtain ⟨N,x,hx,hb,hm⟩ := exists_band hξ hd
  refine ⟨N,⟨x,hb.mem_domain⟩,hx,hb,?_⟩
  intro T hT s c a ε p u j γ q r t hr ht hrt
  obtain ⟨B,hB,hf,hmul⟩ := dilate_conjugate hT _ (shear_sub_ae q r t)
  have hv := hB.trans (shear_increment q r t)
  have he := (hm B _ hf).trans (mul_le_mul_of_nonneg_left hv hd.le)
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ rateFactor_pos.ne',
    abs_of_nonneg (sub_nonneg.mpr hrt),← hmul,← hmul] at he
  have hj := (Complex.abs_re_le_norm _).trans he
  have hi := Family.probability_rate q ((dilate hT).norm_map ξ |>.trans hξ)
    (dilate_center hT hs) hr ht hrt
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re] at hj
  simp only [Family.probability_eq,add_sub_add_left_eq_sub,resize_embed] at hi ⊢
  change (1-δ) * Quantum.Motion.Readout.speed u a j p * (t-r) ≤
    (⟪dilate hT (embed x),Family.shear q t (dilate hT (embed x))⟫_ℂ).re -
    (⟪dilate hT (embed x),Family.shear q r (dilate hT (embed x))⟫_ℂ).re
  linarith only [hi,(abs_le.mp hj).1]

theorem budget (hδ : 0 < δ) :
    ∃ B : ℝ, 1 < B ∧ ∀ T : ℝ, 0 < T → ∃ x : ↥(GroupLaw.domain flow),
      ‖x.val‖ = 1 ∧
      (∀ τ : ℝ, Shift.Supported (Icc (1/T) (B/T)) (fourier (embed (flow τ x.val)))) ∧
      (⟪x.val,energy flow x⟫_ℂ).re ∈ Ioo (1/T) (B/T) ∧
      ‖energy flow x‖ ≤ B/T ∧ Tracks δ T x.val := by
  obtain ⟨N,ψ,hψ,hb,ht⟩ := budget_template hδ
  have ho := hb.expectation hψ
  refine ⟨2*(N:ℝ)+1,ho.1.trans ho.2,?_⟩
  intro T hT
  let x := rescaled hT ψ
  have hnorm : ‖x.val‖ = 1 := ((resize hT).norm_map ψ.val).trans hψ
  have hp : Shift.Supported (Icc (1/T) ((2*(N:ℝ)+1)/T)) (fourier (embed x.val)) :=
    resize_band hT hb
  refine ⟨x,hnorm,?_,strict_band x hnorm hp,?_,ht T hT⟩
  · intro τ
    filter_upwards [hp,fourier_flow τ x.val] with r hr he hr'
    rw [he,hr hr',mul_zero]
  exact (band_norm x (one_div_pos.mpr hT).le hp).trans_eq (by rw [hnorm,mul_one])

#print axioms budget_template
#print axioms budget

end ADM.Slice.Hardy
