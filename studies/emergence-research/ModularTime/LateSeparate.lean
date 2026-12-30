import ModularTime.LateWeights

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology


variable {z w : SeqR} {a x : ℝ}

theorem narrow_sine (z : SeqR) (j : ℕ) : |sin (shifted z j/2)| ≤ |z j| /2 := by
  have m := sin_change (shifted z j/2) (freq j/2)
  rw [half_sin,sub_zero,show shifted z j/2 - freq j/2 = z j/2 by unfold shifted; ring,
    abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at m
  exact m

theorem Narrow.fold (h : Narrow z) (j : ℕ) (v : x ≤ 1/2) :
    |tone (shifted z j) x - tone (shifted z j) (1-x)| ≤ (1-2*x)/10 := by
  let t := shifted z j
  have p : 0 ≤ t := pi_pos.le.trans (h.tail j)
  have e : |t| ≤ 6.32*idx j := (abs_of_nonneg p).le.trans (h.upper j)
  have b : 0 ≤ 1-2*x := by linarith
  change |cos (x*t)-cos ((1-x)*t)| ≤ _
  rw [cos_sub_cos,show (x*t+(1-x)*t)/2 = t/2 by ring,
    show (x*t-(1-x)*t)/2 = -((1-2*x)*t/2) by ring,
    sin_neg,abs_mul,abs_mul,abs_neg,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have s : |sin (t/2)| ≤ (1/32)/idx j/2 :=
    (narrow_sine _ _).trans (div_le_div_of_nonneg_right (h j) (by norm_num))
  have d : |sin ((1-2*x)*t/2)| ≤ (1-2*x)*(6.32*idx j)/2 := by
    refine abs_sin_le_abs.trans ?_
    rw [abs_div,abs_mul,abs_of_nonneg b,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e b) (by norm_num)
  have n := idx_pos j
  refine (mul_le_mul (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 2)) d
    (abs_nonneg _) (by positivity)).trans ?_
  field_simp
  linarith

theorem Small.head (h : Small a) (hx : x ∈ Ico (0:ℝ) (1/2)) :
    0.48*a^2*(1-2*x) ≤ tone a x - tone a (1-x) := by
  have m := h.pos
  have t : 0 < 1-2*x := by linarith [hx.2]
  rw [tone,tone,cos_sub_cos,show (x*a+(1-x)*a)/2=a/2 by ring,
    show (x*a-(1-x)*a)/2 = -(a*(1-2*x)/2) by ring,sin_neg]
  have u := sharp_sin (a := a/2) (by positivity) (by linarith [h.size])
  have v := sharp_sin (a := a*(1-2*x)/2) (by positivity) (by nlinarith [h.size,hx.1])
  have g := mul_le_mul u v (by positivity)
    ((show (0:ℝ) ≤ 0.988*(a/2) by positivity).trans u)
  linarith [mul_pos (sq_pos_of_pos m) t]

theorem Weights.off (h : Weights a z w) (p : Small a) (k : Narrow z)
    (hx : x ∈ Ico (0:ℝ) (1/2)) : mean (test a z w) < test a z w x := by
  have t : 0 < 1-2*x := by linarith [hx.2]
  have u := h.bound.sum
  have l (j : ℕ) :
      w j * tone (shifted z j) (1-x) - w j * tone (shifted z j) x ≤
        w j*((1-2*x)/10) := by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (k.fold j hx.2.le)).1])
      (h.positive j).le
  have e := ((wavesum u (shifted z) (1-x)).sub
    (wavesum u (shifted z) x)).tsum_le_tsum l (u.mul_right _)
  rw [(wavesum u _ _).tsum_sub (wavesum u _ _),u.tsum_mul_right] at e
  have m := u.tsum_le_tsum (fun j => le_abs_self (w j)) u.abs
  have g := mul_le_mul_of_nonneg_right (m.trans h.bound.abs_sum)
    (div_nonneg t.le (show (0:ℝ) ≤ 10 by norm_num))
  have y : 1-x ∈ halfBand := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  rw [← h.same _ y]
  unfold test wave
  linarith [p.head hx,mul_pos (sq_pos_of_pos p.pos) t]

end ModularTime.Alarm

