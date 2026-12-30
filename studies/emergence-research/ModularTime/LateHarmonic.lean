import ModularTime.LateAverage

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


def slope (t x : ℝ) := -(x * sin (x*t))
@[fun_prop] theorem slope_cont (t : ℝ) : Continuous (slope t) := by unfold slope; fun_prop

theorem slope_abs (t x : ℝ) (h : x ∈ Icc (1/2:ℝ) 1) : |slope t x| ≤ 1 := by
  have e : |x| ≤ 1 := abs_le.mpr ⟨by linarith [h.1],h.2⟩
  rw [slope,abs_neg,abs_mul]
  exact mul_le_one₀ e (abs_nonneg _) (abs_sin_le_one _)

theorem mean_tone {t : ℝ} (h : t ≠ 0) :
    mean (tone t) = 2 * (sin t - sin (t/2)) / t := by
  have f (x : ℝ) : HasDerivAt (fun y => sin (y*t)/t) (tone t x) x := by
    convert ((hasDerivAt_id' x).mul_const t).sin.div_const t using 1
    unfold tone
    field_simp
  rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => f x) ((tone_cont _).intervalIntegrable _ _),one_mul,
    show 1/2*t=t/2 by ring]
  ring

theorem mean_slope {t : ℝ} (h : t ≠ 0) (u : sin t = 0) (v : sin (t/2) = 0) :
    mean (slope t) = (2*cos t - cos (t/2))/t := by
  let f := fun x => (x * cos (x*t) - sin (x*t)/t) / t
  have e (x : ℝ) : HasDerivAt f (slope t x) x := by
    have d := (hasDerivAt_id' x).mul_const t
    convert (((hasDerivAt_id' x).mul d.cos).sub (d.sin.div_const t)).div_const t using 1
    unfold slope
    field_simp
    ring
  rw [mean,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => e x) ((slope_cont _).intervalIntegrable _ _)]
  unfold f
  simp only [one_mul,show 1/2*t=t/2 by ring,u,v]
  ring

theorem zero_tone {t : ℝ} (u : sin t = 0) (v : sin (t/2) = 0) (h : t ≠ 0) :
    mean (tone t) = 0 := by rw [mean_tone h,u,v]; simp

theorem slope_bound (t : ℝ) (u : sin t = 0) (v : sin (t/2) = 0) :
    |mean (slope t)| ≤ 3/|t| := by
  by_cases h : t = 0
  · simp [h,slope,mean]
  rw [mean_slope h u v,abs_div]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have c := abs_le.mp (abs_cos_le_one t)
  have d := abs_le.mp (abs_cos_le_one (t/2))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem no_tone (j : ℕ) : mean (tone (freq j)) = 0 :=
  zero_tone (freq_sin j) (half_sin j) (freq_pos j).ne'

theorem tc (s t : ℝ) : 2 * mean (fun x => tone s x * tone t x) =
    mean (tone (s+t)) + mean (tone (s-t)) := by
  rw [← mean_mul,← mean_add (tone_cont _) (tone_cont _)]
  congr 1
  funext x
  simp only [tone,mul_add,mul_sub,cos_add,cos_sub]
  ring

theorem ts (s t : ℝ) : 2 * mean (fun x => tone s x * slope t x) =
    mean (slope (t+s)) + mean (slope (t-s)) := by
  rw [← mean_mul,← mean_add (slope_cont _) (slope_cont _)]
  congr 1
  funext x
  simp only [tone,slope,mul_add,mul_sub,sin_add,sin_sub]
  ring

theorem harm_sum (j k : ℕ) :
    sin (freq j + freq k) = 0 ∧ sin ((freq j + freq k)/2) = 0 := by
  simp [sin_add,add_div,freq_sin,half_sin]

theorem harm_sub (j k : ℕ) :
    sin (freq j - freq k) = 0 ∧ sin ((freq j - freq k)/2) = 0 := by
  simp [sin_sub,sub_div,freq_sin,half_sin]

theorem orth (j k : ℕ) :
    2 * mean (fun x => tone (freq j) x * tone (freq k) x) = if j = k then 1 else 0 := by
  have a := harm_sum j k
  rw [tc,zero_tone a.1 a.2 (add_pos (freq_pos _) (freq_pos _)).ne',zero_add]
  split
  · subst k
    rw [sub_self,show tone 0 = fun _ => 1 by funext x; simp [tone],mean_const]
  next h =>
    have e := harm_sub j k
    refine zero_tone e.1 e.2 (sub_ne_zero.mpr ?_)
    simp [freq,idx,Real.pi_ne_zero,h]

end ModularTime.Alarm

