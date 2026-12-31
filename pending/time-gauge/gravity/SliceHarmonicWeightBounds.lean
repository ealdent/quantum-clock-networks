import SliceHarmonicWeightBase

/-! # Argument formula and global bounds on the real part -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Set Filter Complex
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000

variable {a b t : ℝ} {z : ℂ}

theorem W_re (a b : ℝ) (z : ℂ) : (W a b z).re =
    ((arg (z+b*I)-arg (z-b*I)) - (arg (z+a*I)-arg (z-a*I)))/Real.pi := by
  rw [W,div_mul_eq_mul_div,div_ofReal_re,neg_mul,neg_re,I_mul_re,neg_neg]
  simp only [sub_im,log_im]

private theorem vertical {x y : ℂ} (hx : 0 ≤ x.re) (he : x.re = y.re) (hi : x.im ≤ y.im) :
    arg x ≤ arg y := by
  have hy := hx.trans_eq he
  rcases hx.eq_or_lt with hz|hp
  · by_cases h : x.im < 0
    · rw [arg_eq_neg_pi_div_two_iff.mpr ⟨hz.symm,h⟩]
      exact (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hy)).1
    by_cases h' : 0 < y.im
    · rw [arg_eq_pi_div_two_iff.mpr ⟨(hz.trans he).symm,h'⟩]
      exact (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hx)).2
    exact le_of_eq (congrArg arg (Complex.ext he
      (le_antisymm hi ((le_of_not_gt h').trans (le_of_not_gt h)))))
  have hm {w : ℂ} (hw : 0 < w.re) : arg w ∈ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hw))
  by_contra! h
  have ht := Real.strictMonoOn_tan (hm (hp.trans_eq he)) (hm hp) h
  rw [tan_arg,tan_arg,← he] at ht
  exact ht.not_ge (div_le_div_of_nonneg_right hi hx)

theorem W_bounds (ha : 0 < a) (hab : a < b) (hz : 0 ≤ z.re) :
    (W a b z).re ∈ Icc (0:ℝ) 1 := by
  have hp (u : ℝ) : 0 ≤ (z+u*I).re := by rwa [plus_re]
  have hm (u : ℝ) : 0 ≤ (z-u*I).re := by rwa [minus_re]
  have h (u : ℝ) : (z+u*I).im = z.im + u := by simp
  have h' (u : ℝ) : (z-u*I).im = z.im - u := by simp
  have h₁ : arg (z+a*I) ≤ arg (z+b*I) :=
    vertical (hp a) (by rw [plus_re,plus_re]) (by rw [h a,h b]; exact add_le_add_left hab.le _)
  have h₂ : arg (z-b*I) ≤ arg (z-a*I) :=
    vertical (hm b) (by rw [minus_re,minus_re]) (by rw [h' a,h' b]; linarith only [hab])
  have h₃ : arg (z-a*I) ≤ arg (z+a*I) :=
    vertical (hm a) (by rw [minus_re,plus_re]) (by rw [h' a,h a]; linarith only [ha])
  have h₄ := (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr (hp b))).2
  have h₅ := (abs_le.mp (abs_arg_le_pi_div_two_iff.mpr (hm b))).1
  rw [W_re]
  constructor
  · exact div_nonneg (by linarith only [h₁,h₂]) Real.pi_pos.le
  rw [div_le_one Real.pi_pos]
  linarith only [h₃,h₄,h₅]

theorem W_le (ha : 0 < a) (hab : a < b) (hz : 0 ≤ z.re) (_hr : Regular a b z) :
    (W a b z).re ≤ 1 := (W_bounds ha hab hz).2

#print axioms W_re
#print axioms W_bounds
#print axioms W_le
end ADM.Slice.Confidence.Harmonic
