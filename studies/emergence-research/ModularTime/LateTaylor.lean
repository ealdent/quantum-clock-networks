import ModularTime.LateSlopes

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


theorem sin_change (x y : ℝ) : |sin x - sin y| ≤ |x-y| := by
  rw [sin_sub_sin,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans ?_
  have z := abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at z
  linarith

theorem cos_change (x y : ℝ) : |cos x - cos y| ≤ |x-y| := by
  rw [cos_sub_cos,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have e : 2 * |sin ((x+y)/2)| ≤ 2 := mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _)
  refine (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans ?_
  have z := abs_sin_le_abs (x := (x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at z
  linarith

theorem unitabs {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) : |x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1],hx.2⟩

theorem tone_dist {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) (a b : ℝ) :
    |tone a x-tone b x| ≤ |a-b| := by
  refine (cos_change _ _).trans ?_
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (unitabs hx)

theorem slope_dist {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) (a b : ℝ) :
    |slope a x-slope b x| ≤ |a-b| := by
  unfold slope
  rw [neg_sub_neg,abs_sub_comm,← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (unitabs hx)).trans
    ((sin_change _ _).trans ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (unitabs hx)

theorem tone_diff (a x : ℝ) (d : ℝ) :
    HasDerivAt (fun t => tone (a+t) x) (slope (a+d) x) d := by
  convert (((hasDerivAt_id' d).const_add a).const_mul x).cos using 1
  unfold slope
  ring

theorem tone_remainder {x a b r : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) (t : ℝ)
    (ha : |a| ≤ r) (hb : |b| ≤ r) : |tone (t+a) x-tone (t+b) x -
      (a-b)*slope t x| ≤ |a-b| *r := by
  have part (u v : ℝ) (hu : |u| ≤ r) (hv : |v| ≤ r) (lt : v < u) :
      |tone (t+u) x-tone (t+v) x -(u-v)*slope t x| ≤ |u-v| *r := by
    obtain ⟨z,hz,g⟩ := exists_hasDerivAt_eq_slope (fun d => tone (t+d) x)
      (fun d => slope (t+d) x) lt (by unfold tone; fun_prop) (fun d _ => tone_diff _ _ d)
    have k : |slope (t+z) x-slope t x| ≤ r := by
      refine (slope_dist hx _ _).trans ?_
      rw [add_sub_cancel_left]
      exact abs_le.mpr ⟨(abs_le.mp hv).1.trans hz.1.le,hz.2.le.trans (abs_le.mp hu).2⟩
    rw [eq_div_iff (sub_ne_zero.mpr lt.ne')] at g
    rw [← g,mul_comm _ (u-v),← mul_sub,abs_mul]
    exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  rcases lt_trichotomy b a with e|e|e
  · exact part a b ha hb e
  · simp [e]
  have h := part b a hb ha e
  rw [abs_sub_comm b a] at h
  rw [← abs_neg]
  convert h using 2
  ring

theorem avg_remainder {a b r : ℝ} (t : ℝ) (ha : |a| ≤ r) (hb : |b| ≤ r)
    {g : ℝ → ℝ} (hg : Continuous g) (nn : ∀ x ∈ Icc (1/2:ℝ) 1, 0 ≤ g x)
    {f : ℝ → ℝ} (hf : Continuous f) (fg : ∀ x ∈ Icc (1/2:ℝ) 1, |f x| ≤ g x) :
    |mean (fun x => f x * tone (t+a) x) - mean (fun x => f x * tone (t+b) x)| ≤
      |a-b| *(|mean (fun x => f x * slope t x)| + r*mean g) := by
  let F (x : ℝ) := f x*tone (t+a) x-f x*tone (t+b) x-(a-b)*(f x*slope t x)
  have c : Continuous F := by unfold F; fun_prop
  have G (x : ℝ) (h : x ∈ Icc (1/2:ℝ) 1) : |F x| ≤ (|a-b| *r)*g x := by
    rw [show F x = f x*(tone (t+a) x-tone (t+b) x-(a-b)*slope t x) by unfold F; ring,
      abs_mul,mul_comm _ (g x)]
    exact mul_le_mul (fg x h) (tone_remainder h t ha hb) (abs_nonneg _) (nn x h)
  have H : |mean F| ≤ (|a-b| *r)*mean g := by
    have L := mean_le c (continuous_const.mul hg) (fun x u => (abs_le.mp (G x u)).2)
    have M := mean_le (continuous_const.mul hg) c
      (fun x u => show -(|a-b| *r)*g x ≤ F x by rw [neg_mul]; exact (abs_le.mp (G x u)).1)
    rw [mean_mul] at M L
    exact abs_le.mpr ⟨by rw [neg_mul] at M; linarith,L⟩
  have D := (abs_sub_abs_le_abs_sub (mean (fun x => f x*tone (t+a) x) -
    mean (fun x => f x*tone (t+b) x)) ((a-b)*mean (fun x => f x*slope t x)))
  unfold F at H
  rw [mean_sub (by fun_prop) (by fun_prop),mean_sub (by fun_prop) (by fun_prop),mean_mul] at H
  have o := D.trans H
  rw [abs_mul] at o
  linarith

end ModularTime.Alarm

