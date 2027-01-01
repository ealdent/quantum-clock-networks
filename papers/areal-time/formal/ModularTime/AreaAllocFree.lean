import ModularTime.AreaAllocTangent

/-! The strict comparison passes from a paying tag to every free tag that
ties it. Here G already includes the nonnegative success multiplier. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Allocation
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {a d x y : ℝ} {G : ℝ → ℝ}

theorem active_sine (ha : 0 < a) (hx : x ∈ Icc (0:ℝ) (π/2))
    (hs : 1 < a^2*(1-cos x^2)) : 1 < a*sin x := by
  have hl := sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [pi_pos,hx.2])
  have ht : 1 < (a*sin x)^2 := by
    rw [mul_pow,sin_sq]
    exact hs
  by_contra! hh
  exact ht.not_ge ((pow_le_pow_left₀ (mul_nonneg ha.le hl) hh 2).trans (by norm_num))

theorem free_sine (ha : 0 < a) (hx : x ∈ Icc (0:ℝ) (π/2))
    (hy : y ∈ Icc (0:ℝ) (π/2)) (hd : 0 < d)
    (hs : 1 < a*sin y) (hc : ConcaveOn ℝ (Ici 0) G)
    (ht : ∀ z, π ≤ z → G z ≤ G π)
    (hm : ∀ z ∈ Icc (0:ℝ) π, a*cos z+G z ≤ a*cos x+G x)
    (he : a*cos x+G x ≤ a*cos y+G (y+d)-d) :
    1 < a*sin x := by
  have hh := tangent ha.le (show x ∈ Icc (0:ℝ) π from
    ⟨hx.1, by linarith [pi_pos,hx.2]⟩) (add_nonneg hy.1 hd.le) hc ht hm
  rcases eq_or_ne x y with h|h
  · rwa [h]
  have h' := mul_neg_of_pos_of_neg ha (strict_cos hx hy h)
  by_contra! hn
  linarith only [he,hh,h',mul_le_mul_of_nonneg_right hn hd.le]

theorem imply_angle (ha : 0 < a) (hu : x ∈ Icc (0:ℝ) (π/2))
    (hb : y ∈ Icc (0:ℝ) (π/2)) (h : cos x ≥ cos y)
    (hs : 1 < a*sin x) : 1 < a*sin y := by
  rcases eq_or_ne y x with rfl|hne
  · exact hs
  rcases hne.lt_or_gt with hh|hh
  · exact False.elim ((cos_lt_cos_of_nonneg_of_le_pi hb.1
      (by linarith only [hu.2,pi_pos]) hh).not_ge h)
  exact hs.trans (mul_lt_mul_of_pos_left
    (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [pi_pos,hu.1]) hb.2 hh) ha)

end ModularTime.Gowdy.HistoryReader.Allocation
