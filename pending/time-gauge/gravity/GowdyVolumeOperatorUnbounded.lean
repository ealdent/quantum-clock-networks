import GowdyVolumeOperatorBase

/-! # Unboundedness already on the current packets

Taking the wave space to be nontrivial, large positive bands give
arbitrarily large graph ratios. The construction does not require a
choice of basis or a dimension bound on the wave space.
-/
noncomputable section
namespace ADM.Gowdy.VolumeOperator
open History Filter Set MeasureTheory
open ADM.Quantum.TorusUnitary
open VolumeFlow VolumeTrace VolumeCurrent
open ArealFree (W)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped ENNReal

variable [Nontrivial E]

omit [InnerProductSpace ℂ E] in
private theorem packet (r : ℝ) : ∃ z : Kin E, z ≠ 0 ∧
    ∀ᵐ k : ℝ, k ∉ Icc r (r+1) → z k = 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  have hf : volume (Icc r (r+1)) ≠ ⊤ := by
    rw [Real.volume_Icc]
    finiteness
  let z : Kin E := indicatorConstLp 2 measurableSet_Icc hf v
  refine ⟨z,?_,?_⟩
  · have he : ‖z‖ = ‖v‖ := by
      unfold z
      rw [norm_indicatorConstLp (by norm_num) (by norm_num),measureReal_def,Real.volume_Icc,
        add_sub_cancel_left]
      simp
    exact norm_ne_zero_iff.mp (he ▸ norm_ne_zero_iff.mpr hv)
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc)
    (hμs := hf) (c := v)] with k h hk
  change z k = _ at h
  rw [h,indicator_of_notMem hk]

theorem unbounded (M : ℝ) :
    ∃ x w : Kin E, x ∈ core ∧ TimesK x w ∧ M * ‖x‖ < ‖w‖ := by
  let r := |M|+1
  have hr : 0 ≤ r := by unfold r; positivity
  have hm : M < r := (le_abs_self M).trans_lt (lt_add_one _)
  have hR : 0 ≤ r+1 := by positivity
  obtain ⟨z,hz,hs⟩ := packet (E := E) r
  have hb : Band (r+1) z := by
    filter_upwards [hs] with k h hk
    exact h (fun hv => hk ⟨(neg_nonpos.mpr hR).trans (hr.trans hv.1),hv.2⟩)
  obtain ⟨x,hx,hb',_⟩ := multiply hR hb
  obtain ⟨w,hw,_⟩ := multiply hR hb'
  have hne : x ≠ 0 := by
    intro h
    subst x
    exact hz (times_inj hx times_zero)
  have hl : ‖(r:ℂ) • x‖ ≤ ‖w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hs,hx,hw,Lp.coeFn_smul (r:ℂ) x] with k h hk hk' he
    rw [he,Pi.smul_apply,← hk',norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hr,Real.norm_eq_abs]
    by_cases hmem : k ∈ Icc r (r+1)
    · exact mul_le_mul_of_nonneg_right (hmem.1.trans (le_abs_self k)) (norm_nonneg _)
    rw [← hk,h hmem,smul_zero,norm_zero,mul_zero,mul_zero]
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr] at hl
  exact ⟨x,w,⟨z,hx,r+1,hR,hb',hb⟩,hw,
    (mul_lt_mul_of_pos_right hm (norm_pos_iff.mpr hne)).trans_le hl⟩

theorem no_bounded_extension (B : Kin E →L[ℂ] Kin E)
    (hB : ∀ x w : Kin E, x ∈ core → TimesK x w → B x = w) : False := by
  obtain ⟨x,w,hx,hw,h⟩ := unbounded (E := E) ‖B‖
  rw [← hB x w hx hw] at h
  exact h.not_ge (B.le_opNorm x)

#print axioms unbounded
#print axioms no_bounded_extension

end ADM.Gowdy.VolumeOperator
