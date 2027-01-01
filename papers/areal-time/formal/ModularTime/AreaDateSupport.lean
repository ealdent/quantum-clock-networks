import ModularTime.AreaDateDifference

/-! Dual support for the two-resource lower envelope of the scaled squared error.
The linear price is for excitation, the quadratic price for departure after transport. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Date
open Real Finset
set_option maxHeartbeats 1350000

def risk (s : ℝ) := 1/(1+s^2)
def line (y : ℝ) := 2*y/(1+y^2)^2
def cost (l m u v : ℝ) := risk (u+v)+l*u+m*v^2

theorem risk_pos (s : ℝ) : 0 < risk s := by unfold risk; positivity
theorem line_pos {y : ℝ} (hy : 0 < y) : 0 < line y := by unfold line; positivity

theorem high_gap (s y : ℝ) :
    risk s - risk y + line y*(s-y) =
      (s-y)^2*(2*s*y+y^2-1)/((1+s^2)*(1+y^2)^2) := by
  unfold risk line
  field_simp
  ring

theorem low_gap (s x : ℝ) :
    risk s - risk x + 1/(1+x^2)^2*(s^2-x^2) =
      (s^2-x^2)^2/((1+s^2)*(1+x^2)^2) := by
  unfold risk
  field_simp
  ring

theorem low_min {m x : ℝ} (h : m = 1/(1+x^2)^2 ∨ (x=0 ∧ 1 ≤ m)) (s : ℝ) :
    risk x + m*x^2 ≤ risk s + m*s^2 := by
  rcases h with h|⟨rfl,h⟩
  · rw [h]
    have ht := low_gap s x
    have hn : 0 ≤ risk s - risk x + 1/(1+x^2)^2*(s^2-x^2) := by rw [ht]; positivity
    linarith only [hn]
  · have ht : 0 ≤ risk s - risk 0 + 1/(1+(0:ℝ)^2)^2*(s^2-(0:ℝ)^2) := by
      rw [low_gap]
      positivity
    linarith only [ht,mul_le_mul_of_nonneg_right h (sq_nonneg s)]

variable {u v m x c y : ℝ}

theorem high_min (hy : 0 < y) (hc : c < y)
    (he : risk y + line y*(y-c) + m*c^2 ≤ risk c + m*c^2)
    {s : ℝ} (hs : c ≤ s) : risk y + line y*(y-c) ≤ risk s + line y*(s-c) := by
  have h1 : 0 ≤ risk c-risk y+line y*(c-y) := by linarith only [he]
  rw [high_gap] at h1
  have h2 := nonneg_of_mul_nonneg_right (show 0 ≤ (c-y)^2*(2*c*y+y^2-1) from
    (le_div_iff₀ (by positivity : 0 < (1+c^2)*(1+y^2)^2)).mp h1 |>.trans' (by simp))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hc.ne))
  have h3 : 0 ≤ 2*s*y+y^2-1 := by
    linarith only [h2,mul_le_mul_of_nonneg_right hs hy.le]
  have h4 : 0 ≤ risk s-risk y+line y*(s-y) := by rw [high_gap]; positivity
  linarith only [h4]

structure Contact (x y c m : ℝ) : Prop where
  pos : 0 < y
  order : c < y
  nonneg : 0 < m
  slope : 2*m*c = line y
  low : m = 1/(1+x^2)^2 ∨ (x=0 ∧ 1 ≤ m)
  joint : risk y + line y*(y-c) + m*c^2 = risk x + m*x^2

theorem Contact.dual (h : Contact x y c m) (hu : 0 ≤ u) (v : ℝ) :
    risk x + m*x^2 ≤ cost (line y) m u v := by
  unfold cost
  have hm := h.nonneg
  have hl := h.slope
  rcases le_total (u+v) c with h1|h1
  · refine (low_min h.low (u+v)).trans ?_
    rw [← hl]
    linarith only [mul_nonneg (mul_nonneg hm.le hu) (sub_nonneg.mpr h1),
      mul_nonneg hm.le (sq_nonneg u)]
  have hs := high_min h.pos h.order (m:=m) (h.joint.le.trans (low_min h.low c)) h1
  rw [← h.joint,← hl]
  rw [← hl] at hs
  linarith only [hs,mul_nonneg hm.le (sq_nonneg (v-c))]

end ModularTime.Gowdy.HistoryReader.Date
