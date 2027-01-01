import HJImitation

/-! # Exact reflection needed to mimic a reference width

The ratio B/A recovers the inverse scaled response up to 1/z.
Holding that response fixed therefore translates B/A by a real number.
The modulus of its reflection coefficient equals that of the data.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 620000

def impedance (d : ℂ) (z : ℝ) := B d z / A d z

def reflect (p d : ℂ) : ℝ := ‖d-p‖ / ‖d+p‖

def gap (c c' a : ℝ) : ℝ := (|c'| - |c|) * a / 4

variable {c c' a k z : ℝ} {d d' p : ℂ}

theorem A_nonreal (d : ℂ) (z : ℝ) (hd : d.im ≠ 0) : A d z ≠ 0 := by
  intro e
  have t := congrArg Complex.im e
  simp only [A, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, Complex.zero_im] at t
  have hs := (mul_eq_zero.mp t).resolve_left hd
  have hc : Real.cos z = 0 := by
    simpa only [A, hs, Complex.ofReal_zero, mul_zero, add_zero, Complex.ofReal_eq_zero] using e
  have ht := Real.sin_sq_add_cos_sq z
  rw [hs, hc] at ht
  norm_num at ht

theorem inverse_scaled (hd : d.im ≠ 0) (hz : 0 < z) :
    (scaled d z)⁻¹ = (z:ℂ)⁻¹ - impedance d z := by
  have h₁ := A_nonreal d z hd
  have h₂ := nonreal_ne d z hd
  have h₃ := Complex.ofReal_ne_zero.mpr hz.ne'
  rw [scaled, y, impedance]
  field_simp
  rw [u]

theorem impedance_p (hp : p^2 = -1) (z : ℝ) : impedance p z = p := by
  rw [impedance, div_eq_iff (A_nonreal p z (roots_nonreal hp)), A, B]
  rw [mul_add, ← mul_assoc p p, ← sq, hp, neg_one_mul]
  ring

private theorem A_unit (hp : p^2 = -1) (z : ℝ) : ‖A p z‖ = 1 := by
  have t : ‖A p z‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases roots.mp hp with rfl | rfl <;>
      simp only [A, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.neg_re,
        Complex.neg_im] <;> nlinarith [Real.sin_sq_add_cos_sq z]
  nlinarith [norm_nonneg (A p z)]

theorem impedance_norm (hp : p^2 = -1) (hd : d.im ≠ 0) (z : ℝ) :
    ‖impedance d z - p‖ * ‖A d z‖ = ‖d-p‖ := by
  have e : (impedance d z - p) * A d z = (d-p) * A (-p) z := by
    rw [sub_mul, impedance, div_mul_cancel₀ _ (A_nonreal d z hd)]
    unfold A B
    calc
      _ = (d-p)*(Real.cos z + -p*Real.sin z) - (p^2+1)*Real.sin z := by ring
      _ = _ := by rw [hp, neg_add_cancel, zero_mul, sub_zero]
  rw [← norm_mul, e, norm_mul, A_unit (show (-p)^2 = -1 by rw [neg_sq, hp]), mul_one]

theorem impedance_reflect (hp : p^2 = -1) (hd : d.im ≠ 0) (z : ℝ) :
    reflect p (impedance d z) = reflect p d := by
  have e := impedance_norm (p := -p) (by rw [neg_sq, hp]) hd z
  rw [sub_neg_eq_add, sub_neg_eq_add] at e
  rw [reflect, reflect, ← impedance_norm hp hd z, ← e,
    mul_div_mul_right _ _ (norm_ne_zero_iff.mpr (A_nonreal d z hd))]

theorem impedance_gap (hs : 0 < c*c') (ha : 0 < a) (hk : 0 < k) (hd : 0 < c*d.im)
    (he : modeWidth c' a k d' = modeWidth c a k d) :
    impedance d' (modeArg c' a k) = impedance d (modeArg c a k) + ((gap c c' a / k : ℝ):ℂ) := by
  have hc := left_ne_zero_of_mul hs.ne'
  have hc' := right_ne_zero_of_mul hs.ne'
  have hD : d' = imitate c c' a k d :=
    (fit_iff hc' ha hk ((modeWidth_pos hc ha hk _).mpr hd)).mp he
  have hd' : 0 < c'*d'.im := hD.symm ▸ (imitate_exact hc hc' ha hk hd).1
  have eq : scaled d' (modeArg c' a k) = scaled d (modeArg c a k) := by
    rw [hD, imitate_scaled hs ha hk hd]
  have e := congrArg Inv.inv eq
  rw [inverse_scaled (right_ne_zero_of_mul hd'.ne') (modeArg_pos hc' ha hk),
      inverse_scaled (right_ne_zero_of_mul hd.ne') (modeArg_pos hc ha hk)] at e
  have f : gap c c' a / k = (modeArg c' a k)⁻¹ - (modeArg c a k)⁻¹ := by
    rw [modeArg, modeArg, gap]
    field_simp
  rw [f, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_inv]
  linear_combination -e

private theorem reflect_translate (hp : p^2 = -1) (x : ℝ) :
    reflect p (p+x) = |x| / Real.sqrt (4+x^2) := by
  have h : ‖p + (x:ℂ) + p‖^2 = 4 + x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rcases roots.mp hp with rfl | rfl <;>
      simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] <;> ring
  rw [reflect, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, ← h,
    Real.sqrt_sq (norm_nonneg _)]

theorem fit_reflection (hs : 0 < c*c') (ha : 0 < a) (hk : 0 < k)
    (hp : p^2 = -1) (hd : 0 < c*p.im)
    (he : modeWidth c' a k d' = modeWidth c a k p) :
    reflect p d' = |gap c c' a / k| / Real.sqrt (4+(gap c c' a / k)^2) := by
  have hK := (modeWidth_pos (left_ne_zero_of_mul hs.ne') ha hk _).mpr hd
  have hd' := (modeWidth_pos (right_ne_zero_of_mul hs.ne') ha hk d').mp (by rw [he]; exact hK)
  rw [← impedance_reflect hp (right_ne_zero_of_mul hd'.ne') (modeArg c' a k),
    impedance_gap hs ha hk hd he, impedance_p hp, reflect_translate hp]

#print axioms inverse_scaled
#print axioms impedance_norm
#print axioms impedance_reflect
#print axioms impedance_gap
#print axioms fit_reflection
end ADM.Quantum.HJ.Riccati
