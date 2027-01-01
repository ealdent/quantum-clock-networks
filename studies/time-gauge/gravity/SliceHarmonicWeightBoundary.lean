import SliceHarmonicWeightBounds

/-! # Exact boundary traces of the logarithmic weight -/
noncomputable section
namespace ADM.Slice.Confidence.Harmonic
open Set Filter Complex
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 850000

variable {a b t : ℝ} {z : ℂ}

private theorem arg_plus_pos (h : 0 < t+a) :
    arg (t*I + a*I) = Real.pi/2 := by
  apply arg_eq_pi_div_two_iff.mpr
  simpa using h

private theorem arg_plus_neg (h : t+a < 0) :
    arg (t*I + a*I) = -(Real.pi/2) := by
  apply arg_eq_neg_pi_div_two_iff.mpr
  simpa using h

private theorem arg_minus_pos (h : 0 < t-a) :
    arg (t*I - a*I) = Real.pi/2 := by
  apply arg_eq_pi_div_two_iff.mpr
  simpa using h

private theorem arg_minus_neg (h : t-a < 0) :
    arg (t*I - a*I) = -(Real.pi/2) := by
  apply arg_eq_neg_pi_div_two_iff.mpr
  simpa using h

private theorem covers (h : |t| < a) :
    arg (t*I+a*I) - arg (t*I-a*I) = Real.pi := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  rw [arg_plus_pos (show 0 < t+a by linarith only [hl]),
    arg_minus_neg (sub_neg.mpr hr)]
  ring

private theorem misses (ha : 0 < a) (h : a < |t|) :
    arg (t*I+a*I) - arg (t*I-a*I) = 0 := by
  rcases lt_or_ge t 0 with ht|ht
  · rw [abs_of_neg ht] at h
    rw [arg_plus_neg (show t+a < 0 by linarith only [h]),
      arg_minus_neg (show t-a < 0 by linarith only [ht,ha]),sub_self]
  rw [abs_of_nonneg ht] at h
  rw [arg_plus_pos (show 0 < t+a by linarith only [ht,ha]),
    arg_minus_pos (sub_pos.mpr h),sub_self]

theorem W_outside (ha : 0 < a) (hab : a < b) (ht : |t| < a ∨ b < |t|) :
    (W a b (t*I)).re = 0 := by
  rw [W_re]
  rcases ht with hl|hr
  · rw [covers (hl.trans hab),covers hl,sub_self,zero_div]
  rw [misses (ha.trans hab) hr,misses ha (hab.trans hr),sub_self,zero_div]

theorem W_inside (ha : 0 < a) (_hab : a < b) (ht : a < |t| ∧ |t| < b) :
    (W a b (t*I)).re = 1 := by
  rw [W_re,covers ht.2,misses ha ht.1,sub_zero,div_self Real.pi_pos.ne']

theorem W_zero (ha : 0 < a) (hab : a < b) : W a b 0 = 0 := by
  apply Complex.ext
  · simpa using W_outside ha hab (t := 0) (Or.inl (by simpa using ha))
  rw [W,div_mul_eq_mul_div,div_ofReal_im,neg_mul,neg_im,I_mul_im]
  simp only [sub_re,log_re,zero_sub,zero_add,norm_neg,sub_self,neg_zero,zero_div,zero_im]

private theorem axis_regular (ha : 0 < a) (ht : |t| ≠ a) :
    (t:ℂ)*I + a*I ≠ 0 ∧ (t:ℂ)*I - a*I ≠ 0 := by
  constructor
  · intro h
    have hh : t+a = 0 := by simpa using congrArg Complex.im h
    exact ht (by rw [eq_neg_of_add_eq_zero_left hh,abs_neg,abs_of_pos ha])
  intro h
  have hh : t-a = 0 := by simpa using congrArg Complex.im h
  exact ht (by rw [sub_eq_zero.mp hh,abs_of_pos ha])

theorem regular_axis (ha : 0 < a) (hab : a < b) (h₁ : |t| ≠ a) (h₂ : |t| ≠ b) :
    Regular a b (t*I) :=
  ⟨(axis_regular ha h₁).1,(axis_regular ha h₁).2,axis_regular (ha.trans hab) h₂⟩

theorem regular_zero (ha : 0 < a) (hab : a < b) : Regular a b 0 := by
  simpa using regular_axis ha hab (t := 0) (by simpa using ha.ne)
    (by simpa using (ha.trans hab).ne)

#print axioms W_outside
#print axioms W_inside
#print axioms W_zero
#print axioms regular_axis
#print axioms regular_zero
end ADM.Slice.Confidence.Harmonic
