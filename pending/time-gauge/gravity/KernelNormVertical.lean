import KernelNorm

/-! # The stronger Hilbert input can contain genuinely new information

On a sampler with fixed total volume, every sampled polynomial is the
unit-lapse normal of an input with zero sampled value. Every nonzero lapse
also detects a specific such input. These are exact polynomial identities.
-/
noncomputable section
namespace ADM.Quantum.KernelNorm
open TorusSpace Wheeler MeasureTheory Filter HJ HJ.Oscillation
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)
  {c : ℝ} (h : ∀ᵐ w ∂μ, region.calculus.value (s.q w) metric.v = c)

/-- A single null set suffices for the whole regular kernel. -/
theorem embed_null (p : Wave) :
    embed s p = 0 ↔ ∀ᵐ w ∂μ, p.val (s.q w) = 0 ∧
      ∀ i j : J, ∀ a : Point × Point, KernelControl.regular (s.q w) p i j a = 0 := by
  rw [← norm_eq_zero,← sq_eq_zero_iff,embed_norm,cost,
    integral_eq_zero_iff_of_nonneg (fun _ => KernelTrace.energy_nonneg _ _) (integrable_energy s p)]
  exact eventually_congr (Eventually.of_forall fun _ => KernelTrace.energy_zero _ _)

def vertical (c : ℝ) (p : Wave) : Wave := mult metric.v p - (c:ℂ) • p

include h

private theorem vol_sample (p : Wave) :
    s.embed (mult metric.v p) = (c:ℂ) • s.embed p := by
  apply Lp.ext
  filter_upwards [h, s.embed_ae (mult metric.v p), s.embed_ae p,
    Lp.coeFn_smul (c:ℂ) (s.embed p)] with w hw e a b
  rw [e,b,Pi.smul_apply,a,mult_apply,hw,smul_eq_mul]

theorem forget_vertical (p : Wave) : forget s (embed s (vertical c p)) = 0 := by
  rw [forget_embed,vertical,map_sub,map_smul,vol_sample s h,sub_self]

private theorem vertical_br (A : Module.End ℂ Wave) (p : Wave) :
    s.embed (A (vertical c p)) = s.embed (br A (mult metric.v) p) := by
  rw [vertical,br_apply,map_sub,map_smul,map_sub,map_smul,map_sub,vol_sample s h]

variable (u : Interaction) (Λ : ℝ)

/-- At fixed volume the unit-lapse normal has exact vertical lifts for
the entire sampled polynomial range, with no density assumption on it. -/
theorem vertical_lift (hμ : μ ≠ 0) (p : Wave) :
    ∃ f : Wave, forget s (embed s f) = 0 ∧ normal s u Λ 1 (embed s f) = s.embed p := by
  haveI : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨w,hw⟩ := h.exists
  have hc : (3/4:ℂ) * (c:ℂ) ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr (hw ▸ volume_nonzero (s.q w)))
  let r := ((3/4:ℂ) * (c:ℂ))⁻¹ • p
  refine ⟨vertical c (vertical c r), forget_vertical s h _, ?_⟩
  rw [normal_embed,vertical_br s h,vertical_br s h]
  apply Lp.ext
  filter_upwards [h,s.embed_ae (br (br (H u Λ 1) (mult metric.v)) (mult metric.v) r),
    s.embed_ae p] with v hv e a
  rw [e,a,← smeared_one,H_two_comm,one_mul,one_mul,smeared_one,hv]
  change (3/4:ℂ) * (c:ℂ) * (((3/4:ℂ) * (c:ℂ))⁻¹ * p.val (s.q v)) = _
  rw [← mul_assoc,mul_inv_cancel₀ hc,one_mul]

theorem vertical_detect (hμ : μ ≠ 0) {N : R} (hN : N ≠ 0) :
    ∃ f : Wave, forget s (embed s f) = 0 ∧ normal s u Λ N (embed s f) ≠ 0 := by
  refine ⟨vertical c (mult (smearedVolume N) seed),forget_vertical s h _,?_⟩
  rw [normal_embed,vertical_br s h]
  apply s.embed_ne hμ
  intro z
  have b : br (H u Λ N) (mult metric.v) seed = 0 := by
    have e : br (H u Λ N) (mult metric.v) = br (gravK N) (mult metric.v) := by
      rw [H_base,br,br,add_mul,mul_add,mult_comm]
      abel
    rw [e,gravK_mul]
  have e := H_two_comm u Λ N 1 N seed z
  rw [smeared_one,br_apply,b,map_zero,sub_zero,mul_one,seed_apply,mul_one] at e
  rw [e]
  exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (volume_sq_pos hN z).ne')

theorem no_factor (hμ : μ ≠ 0) {N : R} (hN : N ≠ 0) :
    ¬ ∃ A : Lp ℂ 2 μ → Lp ℂ 2 μ, ∀ x, normal s u Λ N x = A (forget s x) := by
  rintro ⟨A,hA⟩
  obtain ⟨f,hf,hn⟩ := vertical_detect s h u Λ hμ hN
  have e := hA 0
  rw [map_zero,map_zero] at e
  exact hn (by rw [hA,hf,← e])

#print axioms embed_null
#print axioms vertical_lift
#print axioms vertical_detect
#print axioms no_factor
end ADM.Quantum.KernelNorm
