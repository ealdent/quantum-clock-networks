import ModularTime.Cutoff

namespace ModularTime.Zoom
open Real Returns Finset
open scoped ComplexConjugate
noncomputable section
/-! A pointwise estimate with the full-turn constant. -/
def chord (x : ℝ) := 2-2*cos x
def back (x : ℝ) := max (-sin x) 0
def weight (b x : ℝ) := chord x-2*b*sin x+b^2

theorem chord_nonneg (x : ℝ) : 0 ≤ chord x := by unfold chord;linarith [cos_le_one x]
theorem sine_sq (x : ℝ) : sin x ^ 2 ≤ chord x := by
  unfold chord
  nlinarith [sin_sq_add_cos_sq x,sq_nonneg (1-cos x)]

theorem weight_pos (b x : ℝ) : 0 ≤ weight b x := by
  unfold weight
  nlinarith [sine_sq x,sq_nonneg (b-sin x)]

theorem short_cos {x : ℝ} (l : 0 ≤ x) (u : x ≤ π) : x*cos x ≤ sin x := by
  by_cases h : x < π/2
  · have e := le_tan l h
    rw [tan_eq_sin_div_cos,le_div_iff₀ (cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos],h⟩)] at e
    exact e
  have e : cos x ≤ 0 := by
    simpa using strictAntiOn_cos.antitoneOn
      (show π/2 ∈ Set.Icc 0 π by constructor <;> linarith [pi_pos])
      (show x ∈ Set.Icc 0 π from ⟨l,u⟩) (le_of_not_gt h)
  exact (mul_nonpos_of_nonneg_of_nonpos l e).trans (sin_nonneg_of_nonneg_of_le_pi l u)

theorem turn_loss {x : ℝ} (h : 0 ≤ x) :
    2*π * back x ^ 2 ≤ (x-sin x)*chord x := by
  by_cases p : 0 ≤ sin x
  · have e := mul_nonneg (sub_nonneg.mpr (sin_le h)) (chord_nonneg x)
    simpa [back,max_eq_right (neg_nonpos.mpr p)] using e
  have a : π < x := lt_of_not_ge (fun e => p (sin_nonneg_of_nonneg_of_le_pi h e))
  have k : π*(1+cos x) ≤ x-sin x := by
    by_cases t : x ≤ 2*π
    · have e := short_cos (x := 2*π-x) (by linarith) (by linarith)
      rw [cos_two_pi_sub,sin_two_pi_sub] at e
      linarith [mul_nonneg (sub_nonneg.mpr a.le) (sub_nonneg.mpr (cos_le_one x))]
    linarith [mul_le_mul_of_nonneg_left (cos_le_one x) pi_pos.le]
  rw [back,max_eq_left (by linarith : 0 ≤ -sin x),neg_sq]
  apply le_trans _ (mul_le_mul_of_nonneg_right k (chord_nonneg x))
  unfold chord
  linarith [congrArg (fun t : ℝ => π*t) (sin_sq_add_cos_sq x)]
end
end ModularTime.Zoom
