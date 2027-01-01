import ClockFlow.TwoClips

/-! Undoing the attenuation at fixed energy with logarithmic accuracy.
δ ≤ exp(-16L), L ≥ 1. -/
noncomputable section
namespace ClockFlow.Cutoff
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A U F D B V G J : E →L[ℂ] E} {s t r h p q L : ℝ}

theorem reserve (l : 1 ≤ L) : L ≤ exp (2*L) := by linarith [add_one_le_exp (2*L)]

theorem tail_bound {x : ℝ} (l : 1 ≤ L) (h : x^2 ≤ exp (-2*L) + p/L) :
    x ≤ √(1+p)/√L := by
  have k : 0 < L := by linarith
  have a : exp (-2*L)*L ≤ 1 := by
    rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact reserve l
  rw [le_div_iff₀ (by positivity)]
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt k.le]
  have u := mul_le_mul_of_nonneg_right h k.le
  rw [add_mul,div_mul_cancel₀ _ k.ne'] at u
  linarith

theorem heat_bound {δ : ℝ} (l : 1 ≤ L) (e : δ ≤ exp (-16*L)) :
    exp (2*L)^2*Balance.price δ (exp (8*L)) ≤ 19/√L := by
  have k : 0 < L := by linarith
  have m := exp_pos (8*L)
  have w : log (1+exp (8*L)) ≤ 1+8*L := by
    rw [← log_exp (1+8*L),exp_add]
    apply log_le_log (by positivity)
    nlinarith [add_one_le_exp 1,add_one_le_exp (8*L)]
  have q := mul_le_mul_of_nonneg_right e (sq_nonneg (exp (8*L)))
  rw [sq,← exp_add,← exp_add,show -16*L+(8*L+8*L)=0 by ring,exp_zero] at q
  let n := 2*log (1+exp (8*L))+δ*exp (8*L)^2/2
  have t : n ≤ 19*L := by unfold n; rw [sq,← exp_add]; linarith
  have y := reserve l
  have g : √L ≤ L := (sqrt_le_iff.mpr ⟨k.le,by nlinarith⟩)
  have f : n*√L ≤ 19*exp (2*L)^2 := by
    apply (mul_le_mul_of_nonneg_right t (sqrt_nonneg _)).trans
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul y (g.trans y) (sqrt_nonneg _) (exp_pos _).le)
      (by norm_num)
  rw [Balance.price,← mul_div_assoc,div_le_div_iff₀ m (by positivity)]
  change exp (2*L)^2*n*√L ≤ _
  rw [show exp (8*L)=exp (2*L)^2*exp (2*L)^2 by
    rw [sq,← exp_add,← exp_add]; congr 1; ring]
  linarith [mul_le_mul_of_nonneg_left f (sq_nonneg (exp (2*L)))]

end ClockFlow.Cutoff
