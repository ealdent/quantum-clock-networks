import ModularTime.AreaOrientArc

/-! Speed left over after using a bounded angular displacement, in the
continuous experiment and on the sampled frequency circle. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Cutoff
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {c p x y : ℝ}

def excess (c x : ℝ) : ℝ := max (|x|-c) 0

def matchAngle (c x : ℝ) : ℝ := max (-c) (min c x)

def chord (p x : ℝ) : ℝ := 2*p*|sin (x/(2*p))|

def leftOver (p c x : ℝ) : ℝ := max (chord p x-c) 0

theorem paid (h : |y| ≤ c) (x : ℝ) : excess c x ≤ |x-y| :=
  max_le (le_trans (sub_le_sub_left h _) (abs_sub_abs_le_abs_sub x y))
    (abs_nonneg _)

theorem clip (hc : 0 ≤ c) (x : ℝ) :
    |matchAngle c x| ≤ c ∧ |x-matchAngle c x| = excess c x := by
  unfold matchAngle excess
  rcases le_total c x with hx|hx
  · rw [min_eq_left hx,max_eq_right (neg_le_self hc),abs_of_nonneg hc,
        abs_of_nonneg (hc.trans hx),abs_of_nonneg (sub_nonneg.mpr hx),
        max_eq_left (sub_nonneg.mpr hx)]
    exact ⟨le_rfl,rfl⟩
  rw [min_eq_right hx]
  rcases le_total x (-c) with hy|hy
  · rw [max_eq_left hy,abs_neg,abs_of_nonneg hc,abs_of_nonpos (hy.trans (neg_nonpos.mpr hc)),
        abs_of_nonpos (sub_nonpos.mpr hy),max_eq_left (by linarith only [hy] : 0 ≤ -x-c)]
    exact ⟨le_rfl,by ring⟩
  rw [max_eq_right hy,sub_self,abs_zero,max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨hy,hx⟩))]
  exact ⟨abs_le.mpr ⟨hy,hx⟩,rfl⟩

theorem chord_triangle (hp : 0 < p) (x y : ℝ) :
    chord p x ≤ chord p (x-y)+chord p y := by
  unfold chord
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a := (x-y)/(2*p)
  let b := y/(2*p)
  conv_lhs => rw [show x/(2*p)=a+b by unfold a b; ring,sin_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem chord_upper (hp : 0 < p) (x : ℝ) : chord p x ≤ |x| := by
  have hp' : 0 < 2*p := by positivity
  have ht := mul_le_mul_of_nonneg_left
    (abs_sin_le_abs (x := x/(2*p))) hp'.le
  rwa [abs_div,abs_of_pos hp',mul_div_cancel₀ _ hp'.ne'] at ht

theorem chord_lower (hp : 0 < p) (hx : |x| ≤ π*p) :
    2/π*|x| ≤ chord p x := by
  have hp' : 0 < 2*p := by positivity
  have hu : |x/(2*p)| ≤ π/2 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith
  have ht : sin |x/(2*p)| ≤ |sin (x/(2*p))| := by
    rcases le_total 0 (x/(2*p)) with h|h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    rw [abs_of_nonpos h,sin_neg]
    exact neg_le_abs _
  have hb := mul_le_mul_of_nonneg_left
      ((mul_le_sin (abs_nonneg _) hu).trans ht) hp'.le
  rwa [abs_div,abs_of_pos hp',mul_left_comm,mul_div_cancel₀ _ hp'.ne'] at hb

theorem sampled (hp : 0 < p) (hy : |y| ≤ c) (x : ℝ) :
    leftOver p c x ≤ chord p (x-y) := by
  have h := (chord_upper hp y).trans hy
  exact max_le (by linarith only [h,chord_triangle hp x y]) (by unfold chord; positivity)

end ModularTime.Gowdy.HistoryReader.Cutoff
