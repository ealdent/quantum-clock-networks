import GowdyVolumeUVShearTower

/-! # Overlap estimates for two normalized oscillator spinors

The two determinant identities make the real part of the denominator
variation quadratic in the component displacements. Inversion adds a
quadratic remainder when the inverse has norm at most one.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open scoped ComplexConjugate InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {u v x y : ℂ}

private theorem denominator_ne (h1 : ‖u‖^2 - ‖v‖^2 = 1) (h2 : ‖x‖^2 - ‖y‖^2 = 1) :
    conj u * x - conj v * y ≠ 0 := by
  have h₁ : ‖v‖ < ‖u‖ := by nlinarith only [h1,norm_nonneg u,norm_nonneg v]
  have h₂ : ‖y‖ < ‖x‖ := by nlinarith only [h2,norm_nonneg x,norm_nonneg y]
  apply sub_ne_zero.mpr
  intro he
  have hn := congrArg norm he
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj] at hn
  have ht := (mul_le_mul_of_nonneg_left h₂.le (norm_nonneg v)).trans_lt
    (mul_lt_mul_of_pos_right h₁ ((norm_nonneg y).trans_lt h₂))
  exact ht.ne hn.symm

theorem spin_real (h1 : ‖u‖^2 - ‖v‖^2 = 1) (h2 : ‖x‖^2 - ‖y‖^2 = 1) :
    (conj u * x - conj v * y).re - 1 = (‖v-y‖^2 - ‖u-x‖^2)/2 := by
  have ha := Complex.normSq_sub x u
  have hb := Complex.normSq_sub y v
  simp only [Complex.normSq_eq_norm_sq] at ha hb
  rw [norm_sub_rev,mul_comm x] at ha
  rw [norm_sub_rev,mul_comm y] at hb
  rw [Complex.sub_re]
  linarith only [ha,hb,h1,h2]

private theorem inverse_error {D : ℂ} (hne : D ≠ 0) (hz : ‖D⁻¹‖ ≤ 1) :
    ‖D⁻¹ - 1‖ ≤ ‖D - 1‖ ∧ 1 - (D⁻¹).re ≤ (D.re - 1) + ‖D-1‖^2 := by
  have hi : (D-1)*D⁻¹ = 1-D⁻¹ := by rw [sub_mul,mul_inv_cancel₀ hne,one_mul]
  constructor
  · rw [norm_sub_rev,← hi,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  have he : 1 - D⁻¹ = (D-1) + -((D-1)^2 * D⁻¹) := by
    rw [sq,mul_assoc,hi]
    linear_combination (norm := ring1) (-1) * mul_inv_cancel₀ hne
  have hr := congrArg Complex.re he
  rw [Complex.sub_re,Complex.one_re,Complex.add_re,Complex.sub_re,Complex.one_re] at hr
  rw [hr]
  refine add_le_add le_rfl ((Complex.re_le_norm _).trans ?_)
  rw [norm_neg,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) hz

variable {C N r : ℝ}

private theorem denominator_bound (h1 : ‖u‖^2 - ‖v‖^2 = 1) (hC : 1 ≤ C) (hN : 1 ≤ N)
    (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C/N^2) (hd : ‖u-x‖ ≤ C/N^2 * |r|)
    (he : ‖v-y‖ ≤ C/N * |r|) :
    ‖(conj u * x - conj v * y) - 1‖ ≤ 2*C^2/N^2 * |r| := by
  have hc := zero_lt_one.trans_le hC
  have hn := zero_lt_one.trans_le hN
  have hi : conj u * u - conj v * v = 1 := by
    rw [Complex.conj_mul',Complex.conj_mul']
    exact_mod_cast h1
  have h : conj u * x - conj v * y - 1 = conj u * (x-u) - conj v * (y-v) := by
    rw [← hi]
    ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,norm_sub_rev x u,norm_sub_rev y v]
  have he' := he.trans (mul_le_mul_of_nonneg_right (div_le_self hc.le hN) (abs_nonneg _))
  refine (add_le_add (mul_le_mul hu hd (norm_nonneg _) hc.le)
    (mul_le_mul hv he' (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem spin_metric (h1 : ‖u‖^2 - ‖v‖^2 = 1) (h2 : ‖x‖^2 - ‖y‖^2 = 1)
    (hz : ‖(conj u * x - conj v * y)⁻¹‖ ≤ 1) (hC : 1 ≤ C) (hN : 1 ≤ N)
    (hu : ‖u‖ ≤ C) (hv : ‖v‖ ≤ C/N^2) (hd : ‖u-x‖ ≤ C/N^2 * |r|)
    (he : ‖v-y‖ ≤ C/N * |r|) :
    let z := (conj u * x - conj v * y)⁻¹
    ‖z - 1‖ ≤ (8*C^4)/N^2 * |r| ∧ 1 - z.re ≤ (8*C^4)/N^2 * |r|^2 := by
  have hc := zero_lt_one.trans_le hC
  have hn := zero_lt_one.trans_le hN
  have hb := denominator_bound h1 hC hN hu hv hd he
  obtain ⟨hi,hr⟩ := inverse_error (denominator_ne h1 h2) hz
  have hp := pow_le_pow_right₀ hC (by decide : 2 ≤ 4)
  constructor
  · refine hi.trans (hb.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (abs_nonneg _)))
    linarith only [hp,sq_nonneg C]
  rw [spin_real h1 h2] at hr
  refine hr.trans ?_
  calc
    _ ≤ (C/N * |r|)^2 + (2*C^2/N^2 * |r|)^2 := by
      have hy := pow_le_pow_left₀ (norm_nonneg _) he 2
      exact add_le_add (by linarith only [hy,sq_nonneg ‖u-x‖,sq_nonneg ‖v-y‖])
        (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    _ = (C^2/N^2 + 4*C^4/N^4) * |r|^2 := by field_simp; ring
    _ ≤ (8*C^4)/N^2 * |r|^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hq := pow_le_pow_right₀ hN (by decide : 2 ≤ 4)
      refine (add_le_add le_rfl (div_le_div_of_nonneg_left
        (by positivity) (by positivity) hq)).trans ?_
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith only [hp,sq_nonneg C]

#print axioms spin_real
#print axioms spin_metric

end ADM.Gowdy.VolumeUV
