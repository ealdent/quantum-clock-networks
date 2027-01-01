import GowdyVolumeUVShearLocal

/-! # A short-time estimate for the transformed vacuum spinor

The determinant turns a bound on the variation of the first component
into a linear bound on the maximum of the second component. This avoids
any estimate involving the large diagonal frequency.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private theorem max_bound {M U δ : ℝ} (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/2) (hdet : U^2 - M^2 = 1)
    (hr : U - 1 ≤ δ*M) : M ≤ 4*δ := by
  rcases hM.eq_or_lt with hm | hm
  · rw [← hm]
    positivity
  have hu : U ≤ M+1 := by nlinarith only [hdet,hM,hU]
  have ht : M^2 ≤ δ*M*(M+2) := calc
    M^2 = (U-1)*(U+1) := by linarith only [hdet]
    _ ≤ δ*M*(M+2) := mul_le_mul hr (by linarith only [hu]) (by positivity) (by positivity)
  have he : M ≤ δ*(M+2) := by
    apply le_of_mul_le_mul_right _ hm
    linarith only [ht]
  linarith only [he,mul_le_mul_of_nonneg_right hs hM]

theorem SmoothSystem.short_bound {w a b D : ℝ} {u v : ℝ → ℂ}
    (h : SmoothSystem w u v) (hdet : ∀ t, ‖u t‖^2 - ‖v t‖^2 = 1)
    (hi : u a = 1) (hD : 0 ≤ D) (hs : D * |b-a| ≤ 1/2)
    (hg : ∀ t ∈ uIcc a b, |shearRate w t|/4 ≤ D) :
    (∀ t ∈ uIcc a b, ‖v t‖ ≤ 4*(D*|b-a|)) ∧ ‖(u b)⁻¹ - 1‖ ≤ 4*(D*|b-a|)^2 := by
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun t => (h.dv t).continuousAt
  obtain ⟨r,hr,hm⟩ := (isCompact_uIcc (a := a) (b := b)).exists_isMaxOn
    ⟨a,left_mem_uIcc⟩ hc.norm.continuousOn
  have h4 : ‖(4:ℂ)‖ = 4 := by
    simpa only [Complex.ofReal_ofNat] using Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)
  have hd (t) (ht : t ∈ uIcc a b) :
      ‖Complex.I * (shearRate w t:ℂ)/4 * v t‖ ≤ D * ‖v r‖ := by
    rw [norm_mul,norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,h4]
    exact mul_le_mul (hg t ht) (hm ht) (norm_nonneg _) hD
  have hu (t) (ht : t ∈ uIcc a b) : ‖u t - 1‖ ≤ D * |b-a| * ‖v r‖ := by
    have he := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u) (f' := fun s => Complex.I * (shearRate w s:ℂ)/4 * v s)
      (fun s _ => (h.du s).hasDerivWithinAt) hd left_mem_uIcc ht
    rw [hi,Real.norm_eq_abs] at he
    rw [mul_right_comm]
    exact he.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) (by positivity))
  have hh : ‖u r‖ - 1 ≤ D * |b-a| * ‖v r‖ := by
    simpa only [norm_one] using (norm_sub_norm_le (u r) 1).trans (hu r hr)
  have hM := max_bound (norm_nonneg _) (norm_nonneg _) (by positivity) hs (hdet r) hh
  refine ⟨fun t ht => (hm ht).trans hM,?_⟩
  have hb : 1 ≤ ‖u b‖ := by nlinarith only [hdet b,norm_nonneg (u b),sq_nonneg ‖v b‖]
  have hn : u b ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hb)
  have he : (u b)⁻¹ - 1 = (u b)⁻¹ * (1 - u b) := by rw [mul_sub,mul_one,inv_mul_cancel₀ hn]
  rw [he,norm_mul,norm_inv,norm_sub_rev]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hb)).trans ?_
  refine (hu b right_mem_uIcc).trans ?_
  exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ D * |b-a|)).trans_eq (by ring)

#print axioms SmoothSystem.short_bound

end ADM.Gowdy.VolumeUV
