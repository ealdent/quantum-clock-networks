import GowdyArealFourier
import GowdyArealWindow
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Pointwise Fourier readout with a finite momentum band

The cutoff is on the input. Taking the adjoint of a constant section on
that band implements integration against a phase, independently of the
choice of representatives. -/

noncomputable section
namespace ADM.Gowdy.VolumeTrace
open History MeasureTheory Set Filter ArealFourier ArealWindow
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 250000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : ℝ} {x : Kin E}

def Band (R : ℝ) (x : Kin E) : Prop :=
  ∀ᵐ k : ℝ, k ∉ Icc (-R) R → x k = 0

theorem band_finite (R : ℝ) : volume (Icc (-R) R) ≠ ⊤ := by
  rw [Real.volume_Icc]
  finiteness

def cut (R : ℝ) : Kin E →L[ℂ] Kin E :=
  event (measurableSet_Icc (a := -R) (b := R))

omit [CompleteSpace E] in
theorem cut_ae (R : ℝ) (x : Kin E) :
    ⇑(cut R x) =ᵐ[volume] (Icc (-R) R).indicator ⇑x :=
  event_ae _ x

omit [CompleteSpace E] in
theorem Band.cut_eq (hx : Band R x) : cut R x = x := by
  apply Lp.ext
  filter_upwards [cut_ae R x,hx] with k hk hs
  rw [hk]
  by_cases h : k ∈ Icc (-R) R
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hs h]

omit [CompleteSpace E] in
theorem cut_band (R : ℝ) (x : Kin E) : Band R (cut R x) := by
  filter_upwards [cut_ae R x] with k hk hs
  rw [hk,indicator_of_notMem hs]

omit [CompleteSpace E] in
theorem cut_integrable (R : ℝ) (x : Kin E) : Integrable (⇑(cut R x)) :=
  ((integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_Lp_of_measure_ne_top x (by norm_num) (band_finite R))).congr
      (cut_ae R x).symm

omit [CompleteSpace E] in
theorem Band.integrable (hx : Band R x) : Integrable (⇑x) := by
  simpa only [hx.cut_eq] using cut_integrable R x

private def sectionMap (R : ℝ) : E →L[ℂ] Kin E where
  toFun v := indicatorConstLp 2 measurableSet_Icc (band_finite R) v
  map_add' _ _ := indicatorConstLp_add.symm
  map_smul' a v := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
        (hμs := band_finite R) (c := a • v),
      Lp.coeFn_smul a (indicatorConstLp 2 measurableSet_Icc (band_finite R) v),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := band_finite R) (c := v)]
      with k h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,h₃]
    by_cases hk : k ∈ Icc (-R) R <;> simp [hk]
  cont := by
    apply LipschitzWith.continuous (K := ⟨(volume.real (Icc (-R) R)) ^ (1 / 2 : ℝ),
      by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm,dist_eq_norm,indicatorConstLp_sub,norm_indicatorConstLp (by norm_num)
      (by norm_num)]
    simp [mul_comm]

omit [CompleteSpace E] in
private theorem section_norm (R : ℝ) (v : E) :
    ‖sectionMap R v‖ = Real.sqrt (2*R) * ‖v‖ := by
  change ‖indicatorConstLp 2 measurableSet_Icc (band_finite R) v‖ = _
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),measureReal_def,Real.volume_Icc,
    sub_neg_eq_add,← two_mul]
  by_cases h : 0 ≤ 2*R
  · rw [ENNReal.toReal_ofReal h,Real.sqrt_eq_rpow]
    simp [mul_comm]
  rw [ENNReal.ofReal_of_nonpos (le_of_not_ge h),Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h)]
  norm_num

private theorem section_adjoint (R : ℝ) (x : Kin E) :
    ContinuousLinearMap.adjoint (sectionMap R) x = ∫ k in Icc (-R) R, x k := by
  apply ext_inner_left ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ measurableSet_Icc (band_finite R) v x

/-- Fourier evaluation at c following the cutoff to [-R,R]. -/
def T (R c : ℝ) : Kin E →L[ℂ] E :=
  (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) •
    ((ContinuousLinearMap.adjoint (sectionMap R)).comp
      (ArealFree.W 0 (-c)).toLinearIsometry.toContinuousLinearMap)

theorem T_apply (R c : ℝ) (x : Kin E) :
    T R c x = (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) •
      ∫ k in Icc (-R) R, Weyl.phase (-c*k) • x k := by
  change (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.adjoint (sectionMap R) (ArealFree.W 0 (-c) x) = _
  rw [section_adjoint]
  congr 1
  apply integral_congr_ae
  filter_upwards [(ArealFree.W_ae 0 (-c) x).filter_mono ae_restrict_le] with k hk
  rw [hk,zero_div,sub_zero]

theorem T_integral (hx : Band R x) (c : ℝ) :
    T R c x = (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ) •
      ∫ k : ℝ, Weyl.phase (-c*k) • x k := by
  rw [T_apply,← integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  filter_upwards [hx] with k hk
  by_cases h : k ∈ Icc (-R) R
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h,hk h,smul_zero]

theorem T_joint (R : ℝ) :
    Continuous (fun p : ℝ × Kin E => T R p.1 p.2) := by
  have hf : Continuous (fun p : ℝ × Kin E => ((0 : ℝ),-p.1,p.2)) :=
    continuous_const.prodMk (continuous_fst.neg.prodMk continuous_snd)
  have hw := (ArealFree.W_joint (E := E)).comp hf
  have hs := (ContinuousLinearMap.adjoint (sectionMap (E := E) R)).continuous.comp hw
  have ht := hs.const_smul (((Real.sqrt (2*Real.pi))⁻¹ : ℝ) : ℂ)
  simp only [Function.comp_def] at ht
  exact ht

theorem T_continuous (R : ℝ) (x : Kin E) : Continuous (fun c => T R c x) := by
  have hx : Continuous (fun c : ℝ => (c,x)) := continuous_id.prodMk continuous_const
  have h := (T_joint (E := E) R).comp hx
  simp only [Function.comp_def] at h
  exact h

omit [CompleteSpace E] in
private theorem norm_scaled (z : ℂ) (F : Kin E →L[ℂ] E) : ‖z • F‖ = ‖z‖ * ‖F‖ := by
  apply le_antisymm (ContinuousLinearMap.opNorm_smul_le z F)
  by_cases hz : z = 0
  · simp [hz]
  have h := ContinuousLinearMap.opNorm_smul_le z⁻¹ (z • F)
  rw [inv_smul_smul₀ hz,norm_inv] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hz)).mp h

private theorem norm_T_eq (R c : ℝ) :
    ‖T (E := E) R c‖ = (Real.sqrt (2*Real.pi))⁻¹ * ‖sectionMap (E := E) R‖ := by
  rw [T,norm_scaled,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,LinearIsometryEquiv.norm_map]

private theorem norm_const_eq (R : ℝ) :
    (Real.sqrt (2*Real.pi))⁻¹ * Real.sqrt (2*R) = Real.sqrt (R/Real.pi) := by
  rw [← Real.sqrt_inv,← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

theorem T_norm_le (R c : ℝ) : ‖T (E := E) R c‖ ≤ Real.sqrt (R/Real.pi) := by
  rw [norm_T_eq,← norm_const_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v =>
    (section_norm R v).le

theorem T_bound (R c : ℝ) (x : Kin E) : ‖T R c x‖ ≤ Real.sqrt (R/Real.pi) * ‖x‖ :=
by
  have ht := (T (E := E) R c).le_opNorm x
  exact ht.trans (mul_le_mul_of_nonneg_right (T_norm_le (E := E) R c) (norm_nonneg x))

theorem T_norm [Nontrivial E] (R c : ℝ) : ‖T (E := E) R c‖ = Real.sqrt (R/Real.pi) := by
  apply le_antisymm (T_norm_le _ _)
  rw [norm_T_eq,← norm_const_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  have h := (sectionMap R).le_opNorm v
  rw [section_norm] at h
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp h

#print axioms T_norm_le
#print axioms T_bound
#print axioms T_norm

#print axioms Band
#print axioms band_finite
#print axioms cut
#print axioms cut_ae
#print axioms Band.cut_eq
#print axioms cut_band
#print axioms cut_integrable
#print axioms Band.integrable
#print axioms T
#print axioms T_apply
#print axioms T_integral
#print axioms T_joint
#print axioms T_continuous

end ADM.Gowdy.VolumeTrace
