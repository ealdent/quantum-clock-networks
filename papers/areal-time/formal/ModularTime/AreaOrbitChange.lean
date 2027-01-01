import ModularTime.AreaOrbitBound

/-! Control a shift of the arctangent baseline. All estimates are
uniform in the oscillation amplitude. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Set
set_option maxHeartbeats 1050000

theorem slope_bound {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ z, HasDerivAt f (f' z) z)
    (hd : ∀ z, |f' z| ≤ C) (x y : ℝ) : |f x-f y| ≤ C*|x-y| := by
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ))
    |>.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hf z).hasDerivWithinAt)
      (fun z _ => by rw [Real.norm_eq_abs]; exact hd z) (mem_univ y) (mem_univ x)

theorem angle_lip (x y : ℝ) : |arctan x-arctan y| ≤ |x-y| := by
  have hd (z : ℝ) : |1/(1+z^2)| ≤ 1 := by
    rw [abs_of_pos (by positivity : 0 < 1/(1+z^2)),div_le_one (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg z)
  simpa only [one_mul] using slope_bound hasDerivAt_arctan hd x y

theorem sine_lip (x y : ℝ) : |sin x-sin y| ≤ |x-y| := by
  simpa only [one_mul] using slope_bound hasDerivAt_sin abs_cos_le_one x y

theorem derived_lip (x y : ℝ) :
    |1/(1+x^2)-1/(1+y^2)| ≤ |x-y| := by
  have h : |x+y| ≤ (1+x^2)*(1+y^2) := by
    have h' : ∀ u : ℝ, 2*|u| ≤ 1+u^2 := fun u => by
      linarith only [sq_nonneg (1-|u|),sq_abs u]
    linarith only [h' x,h' y,abs_add_le x y,sq_nonneg x,sq_nonneg y,
      mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  have he : 1/(1+x^2)-1/(1+y^2) = (y-x)*(x+y)/((1+x^2)*(1+y^2)) := by
    have hx : 0 < 1+x^2 := by positivity
    have hy : 0 < 1+y^2 := by positivity
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (show 0 < (1+x^2)*(1+y^2) by positivity),
    abs_mul,abs_sub_comm,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem interaction (x y : ℝ) :
    |arctan (x+y)-arctan x-arctan y| ≤ |x| * |y| := by
  have hf (z : ℝ) : HasDerivAt (fun t => arctan (x+t)-arctan t)
      (1/(1+(x+z)^2)-1/(1+z^2)) z := by
    have h := (hasDerivAt_arctan (x+z)).comp z ((hasDerivAt_id' z).const_add x)
    simpa only [Function.comp_def,mul_one] using h.sub (hasDerivAt_arctan z)
  have hd (z : ℝ) : |1/(1+(x+z)^2)-1/(1+z^2)| ≤ |x| := by
    simpa only [add_sub_cancel_right] using derived_lip (x+z) z
  have h := slope_bound hf hd y 0
  rw [add_zero,arctan_zero,sub_zero,sub_zero,sub_right_comm] at h
  exact h

theorem angle_cap (x : ℝ) : |arctan x| ≤ 2 := by
  apply (abs_le.mpr ⟨(arctan_mem_Ioo x).1.le,(arctan_mem_Ioo x).2.le⟩).trans
  linarith only [pi_le_four]

end ModularTime.Gowdy.Typical
