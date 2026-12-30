import ModularTime.LateCenter

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


variable {a d : ℝ}

theorem sharp_sin (p : 0 ≤ a) (m : a ≤ 1/4) : (0.988:ℝ)*a ≤ sin a := by
  have h := Real.sin_bound (x := a) (by rw [abs_of_nonneg p]; linarith)
  rw [abs_of_nonneg p] at h
  have e := (abs_le.mp h).1
  have t : a^2 ≤ 1/16 := by nlinarith
  have z : a^3 ≤ a/16 := by nlinarith [mul_le_mul_of_nonneg_right t p]
  nlinarith [mul_le_mul_of_nonneg_right m (pow_nonneg p 3)]

theorem cos_rise (hd : |d| ≤ 1/5) : (0.09:ℝ)*d^2 ≤ cos (9/10*d)-cos d := by
  have h (x : ℝ) (p : 0 ≤ x) (q : x ≤ 1/5) :
      (0.09:ℝ)*x^2 ≤ cos (9/10*x)-cos x := by
    rw [cos_sub_cos,show (9/10*x+x)/2=19/20*x by ring,
      show (9/10*x-x)/2=-(x/20) by ring,sin_neg]
    have a := sharp_sin (a := 19/20*x) (by positivity) (by linarith)
    have b := sharp_sin (a := x/20) (by positivity) (by linarith)
    nlinarith [mul_le_mul a b (by positivity) ((by positivity : 0 ≤ (0.988:ℝ)*(19/20*x)).trans a)]
  rcases le_total 0 d with p|p
  · exact h _ p (by rwa [abs_of_nonneg p] at hd)
  have u := h (-d) (by linarith) (by rwa [abs_of_nonpos p] at hd)
  simpa only [neg_sq,mul_neg,cos_neg] using u

theorem cos_drop (hd : |d| ≤ π) : (0.19:ℝ)*d^2 ≤ 1-cos d := by
  have e : (0.19:ℝ) ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_pos,pi_lt_d2]
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg d),
    Real.cos_le_one_sub_mul_cos_sq hd]

structure Small (a : ℝ) : Prop where
  pos : 0 < a
  size : a ≤ 1/4

theorem Small.u (h : Small a) : a ≤ π := by linarith [h.size,pi_gt_three]
theorem Small.hole (h : Small a) : 0 < 1-cos a := by
  have e := cos_drop (show |a| ≤ π by rw [abs_of_pos h.pos]; exact h.u)
  nlinarith [sq_pos_of_pos h.pos]
theorem Small.cap (h : Small a) : 1-cos a ≤ 1/32 := by
  nlinarith [h.pos,h.size,Real.one_sub_sq_div_two_le_cos (x := a)]

def ratio (a : ℝ) (u : SeqR) := V u a/(1-cos a)
def gain (a : ℝ) (u : SeqR) (j : ℕ) (d : ℝ) :=
  ratio a u * (cos d-1) + (V u (freq j+d)-V u (freq j))

variable {u v : SeqR}

theorem Small.ratio_min (p : Small a) (h : Ball u (1/32)) : 31 ≤ ratio a u := by
  rw [ratio,le_div_iff₀ p.hole]
  linarith [V_mono h a p.pos.le p.u,p.cap]

theorem Small.ratio_dist (p : Small a) (h : Ball u (1/32)) (g : Ball v (1/32))
    {s : ℝ} (z : Ball (u-v) s) : |ratio a u-ratio a v| ≤ 4*s := by
  rw [ratio,ratio,← sub_div,V_sub h.sum g.sum,abs_div,abs_of_pos p.hole,
    div_le_iff₀ p.hole]
  exact correction_near z p.pos.le p.u

theorem gain_zero (a : ℝ) (u : SeqR) (j : ℕ) : gain a u j 0 = 0 := by simp [gain]

theorem Small.first_window (p : Small a) (h : Ball u (1/32))
    {j : ℕ} (hd : |d| ≤ π) (g : 0 ≤ gain a u j d) : |d| ≤ 1/5 := by
  unfold gain at g
  have z := V_dist h (freq j+d) (freq j)
  rw [add_sub_cancel_left] at z
  have m := mul_le_mul (p.ratio_min h) (cos_drop hd)
    (show 0 ≤ (0.19:ℝ)*d^2 by positivity) (by linarith [p.ratio_min h])
  nlinarith [le_abs_self (V u (freq j+d)-V u (freq j)),sq_abs d,
    sq_nonneg (|d| - 1/5)]

end ModularTime.Alarm

