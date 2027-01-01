import SliceMeanConfidenceBase

/-! # A confidence floor requiring only bounded shifted mean energy -/
noncomputable section
namespace ADM.Slice.Confidence
open Filter Set Pair GroupLaw Resolve
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {U : ℝ → Op E} {v : E} {B c δ ε T a C : ℝ}

def normalized (hu : GroupLaw U) (v : E) (τ : ℝ) : ↥(GroupLaw.domain U) :=
  (‖orbitAverage U v τ‖ : ℂ)⁻¹ • hu.avg v τ

theorem normalized_limit (hu : GroupLaw U) (hv : ‖v‖ = 1) :
    Tendsto (fun τ => (normalized hu v τ).val) (𝓝[>] 0) (𝓝 v) := by
  have ht := orbitAverage_tendsto U hu.joint hu.zero v
  have hn : (‖v‖ : ℂ) ≠ 0 := by rw [hv]; simp
  have h := (ht.norm.ofReal.inv₀ hn).smul ht
  rwa [hv,Complex.ofReal_one,inv_one,one_smul] at h

theorem normalized_unit (hu : GroupLaw U) (hv : ‖v‖ = 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖(normalized hu v τ).val‖ = 1 := by
  have ht := orbitAverage_tendsto U hu.joint hu.zero v
  have hn : 0 < ‖v‖ := by rw [hv]; exact zero_lt_one
  filter_upwards [ht.norm.eventually (lt_mem_nhds hn)] with τ hτ
  change ‖(‖orbitAverage U v τ‖ : ℂ)⁻¹ • orbitAverage U v τ‖ = 1
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_norm,inv_mul_cancel₀ hτ.ne']

omit [CompleteSpace E] in
private theorem scale_form (x : ↥(GroupLaw.domain U)) (c r : ℝ) :
    form U c ((r:ℂ) • x) = r^2 * form U c x := by
  rw [form,form,Submodule.coe_smul_of_tower,map_smul,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem normalized_form (hu : GroupLaw U) (v : E) (c τ : ℝ) :
    form U c (normalized hu v τ) = avgForm U c v τ / ‖orbitAverage U v τ‖^2 := by
  rw [normalized,← Complex.ofReal_inv,scale_form,hu.avgForm_eq,inv_pow,div_eq_inv_mul]

/-- Uniform overlap control on the separated window constrains every unit
state of bounded shifted mean, including states outside the generator domain. -/
theorem unavoidable_mean (hu : GroupLaw U) (hl : Lower U c) (hv : ‖v‖ = 1)
    (hb : MeanBound U c v B) (ha : 0 < a) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, a < |t| → |t| < 36*a → ‖⟪v,U t v⟫_ℂ‖ ≤ C) :
    Real.exp (-14*a*B) ≤ C := by
  obtain ⟨m,_,hm,_,hlim⟩ := hb.limit hu hl
  have hden := (orbitAverage_tendsto U hu.joint hu.zero v).norm.pow 2
  rw [hv,one_pow] at hden
  have hnlim := hlim.div hden one_ne_zero
  rw [div_one] at hnlim
  have hL := (hnlim.const_mul (-14*a)).rexp
  have hR := (tendsto_const_nhds (x := C)).add ((tendsto_const_nhds (x := (2:ℝ))).mul
    ((normalized_limit hu hv).sub (tendsto_const_nhds (x := v))).norm)
  rw [sub_self,norm_zero,mul_zero,add_zero] at hR
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by linarith : -14*a ≤ 0))).trans ?_
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [normalized_unit hu hv] with τ hn
  have hE := normalized_form hu v c τ
  rw [form,hn,one_pow,mul_one] at hE
  rw [Pi.div_apply, ← hE]
  exact unavoidable hu hl hn ha _ (by positivity) fun t ht ht' =>
    (close_overlap hu hn hv t).trans (add_le_add_right (h t ht ht') _)

variable {ι : Type} [Fintype ι] (D : Detector ι E)

/-- The operational error floor uses a mean-energy budget only.
No generator-domain or finite energy-variance hypothesis on v is needed. -/
theorem confidence_floor_mean (hu : GroupLaw U) (hl : Lower U c)
    (hv : ‖v‖ = 1) (hb : ∀ τ : ℝ, 0 < τ → avgForm U c v τ ≤ B)
    (hd : 0 < δ) (he : 0 ≤ ε) (hT : 144*δ ≤ T) (h : Reads U D v T δ ε) :
    Real.exp (-56*δ*B) / 4 ≤ ε := by
  have hret : Real.exp (-14*(2*δ)*B) ≤ 2*Real.sqrt ε :=
    unavoidable_mean hu hl hv hb (by positivity) (by positivity)
      (fun _ ha h' => overlap_read D hu hv hd.le he h ha (by linarith))
  have h' := pow_le_pow_left₀ (Real.exp_pos _).le hret 2
  rw [mul_pow,Real.sq_sqrt he,sq,← Real.exp_add] at h'
  rw [show -56*δ*B = -14*(2*δ)*B + -14*(2*δ)*B by ring]
  linarith

#print axioms normalized_limit
#print axioms normalized_unit
#print axioms normalized_form
#print axioms unavoidable_mean
#print axioms confidence_floor_mean
end ADM.Slice.Confidence
