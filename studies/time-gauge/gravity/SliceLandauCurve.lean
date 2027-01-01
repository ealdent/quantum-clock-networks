import TorusUnitaryDuhamel

/-! # Landau's derivative estimate for curves in a real normed space -/
noncomputable section
namespace ADM.Slice
open Set

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g k : ℝ → F} {B C : ℝ}

/-- Symmetric Taylor remainder with a uniform second derivative bound.
No continuity assumption on the second derivative is used. -/
theorem symmetric_remainder (hf : ∀ r, HasDerivAt f (g r) r)
    (hg : ∀ r, HasDerivAt g (k r) r) (hb : ∀ r, ‖k r‖ ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖f t - f (-t) - (2*t) • g 0‖ ≤ B * t^2 := by
  have hl (r : ℝ) : ‖g r - g 0‖ ≤ B * |r| := by
    simpa only [sub_zero,Real.norm_eq_abs] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := g) (f' := k) (fun x _ => (hg x).hasDerivWithinAt)
        (fun x _ => hb x) (mem_univ 0) (mem_univ r)
  let R := fun r : ℝ => f r - f (-r) - (2*r) • g 0
  let D := fun r : ℝ => (g r - g 0) + (g (-r) - g 0)
  have hd (r : ℝ) : HasDerivAt R (D r) r := by
    have hn := (hf (-r)).scomp r (hasDerivAt_id' r).neg
    have he := ((hf r).sub hn).sub (((hasDerivAt_id' r).const_mul 2).smul_const (g 0))
    have eq : D r = g r - (-1:ℝ) • g (-r) - (2 * 1 : ℝ) • g 0 := by
      rw [mul_one,neg_one_smul,two_smul]
      unfold D
      abel
    rw [eq]
    exact he
  have hc (r : ℝ) : HasDerivAt (fun x : ℝ => B * x^2) (2 * B * r) r := by
    have he := ((hasDerivAt_id' r).pow 2).const_mul B
    convert he using 1
    norm_num
    ring
  have ha : ‖R 0‖ ≤ B * (0:ℝ)^2 := by simp [R]
  have hD (r : ℝ) (hr : r ∈ Ico 0 t) : ‖D r‖ ≤ 2 * B * r := by
    refine ((norm_add_le _ _).trans (add_le_add (hl r) (hl (-r)))).trans_eq ?_
    rw [abs_neg,abs_of_nonneg hr.1]
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun r _ => (hd r).continuousAt.continuousWithinAt)
    (fun r _ => (hd r).hasDerivWithinAt) ha hc hD (right_mem_Icc.mpr ht)

/-- A symmetric finite difference, valid also when either bound is zero. -/
theorem landau_step (hf : ∀ r, HasDerivAt f (g r) r)
    (hg : ∀ r, HasDerivAt g (k r) r) (hc : ∀ r, ‖f r‖ ≤ C)
    (hb : ∀ r, ‖k r‖ ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    2 * t * ‖g 0‖ ≤ 2 * C + B * t^2 := by
  have eq : ‖(2*t) • g 0‖ = 2 * t * ‖g 0‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← eq]
  calc
    _ = ‖(f t - f (-t)) - (f t - f (-t) - (2*t) • g 0)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ 2 * C + B * t^2 := add_le_add
      (((norm_sub_le _ _).trans (add_le_add (hc _) (hc _))).trans_eq (two_mul C).symm)
      (symmetric_remainder hf hg hb ht)

/-- Whole-line Landau inequality at the origin, with constant two in squared form. -/
theorem landau_curve (hf : ∀ r, HasDerivAt f (g r) r)
    (hg : ∀ r, HasDerivAt g (k r) r) (hc : ∀ r, ‖f r‖ ≤ C)
    (hb : ∀ r, ‖k r‖ ≤ B) : ‖g 0‖^2 ≤ 2 * C * B := by
  have hC := (norm_nonneg _).trans (hc 0)
  have hB := (norm_nonneg _).trans (hb 0)
  rcases hB.eq_or_lt with he|hB
  · by_cases hg0 : ‖g 0‖ = 0
    · simp [hg0,← he]
    have h := landau_step hf hg hc hb (t := (C+1)/‖g 0‖) (by positivity)
    rw [← he,zero_mul,add_zero,mul_assoc,div_mul_cancel₀ _ hg0] at h
    linarith only [h]
  have h := landau_step hf hg hc hb (t := ‖g 0‖/B) (by positivity)
  have hn : ‖g 0‖ / B * ‖g 0‖ ≤ 2 * C := by
    have hq := congrArg (fun x : ℝ => x * (‖g 0‖/B)) (mul_div_cancel₀ ‖g 0‖ hB.ne')
    linarith only [h,hq]
  calc
    _ = (‖g 0‖ / B * ‖g 0‖) * B := by
      rw [mul_right_comm,div_mul_cancel₀ _ hB.ne',sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hB.le

#print axioms symmetric_remainder
#print axioms landau_step
#print axioms landau_curve

end ADM.Slice
