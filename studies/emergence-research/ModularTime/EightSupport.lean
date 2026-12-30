import ModularTime.PlanarGap

noncomputable section
namespace ModularTime.Undated
open Real

/-- The weight on the edge joining the outer two directions. -/
def k : ℝ := 3 * √3 / 8

theorem k_pos : 0 < k := by unfold k; positivity

theorem k_sq : k^2 = 27/64 := by
  unfold k
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma small {m n P Q : ℝ} (hm : -1 ≤ m) (hs : m ≤ 1/7) (hn : n ≤ 1)
    (p : P^2 = 4*m^2+1-4*m*n) (q : Q^2 = 4*(1+m)*(1+n)) :
    P+Q ≤ 2*k*(3+m^2) := by
  have h : 2*m ≤ (1-2*m)*(1+m)*7/9 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hs)]
  have hp : P ≤ 1-2*m + 7/9*(1+m)*(1-n) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-2*m by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hn),
      sq_nonneg (P-(1-2*m)),p]
  have hq : Q ≤ 9/7 + 7/9*(1+m)*(1+n) := by
    nlinarith only [q, sq_nonneg (Q-18/7)]
  have hk : 83/64 ≤ 2*k := by nlinarith [k_sq,k_pos]
  nlinarith only [hp,hq, mul_le_mul_of_nonneg_right hk (show 0 ≤ 3+m^2 by positivity),
    sq_nonneg (m+1/6)]

private lemma large {m n P Q : ℝ} (hm : 1/7 ≤ m)
    (p : P^2 = 4*m^2+1-4*m*n) (q : Q^2 = 4*(1+m)*(1+n)) :
    P+Q ≤ 2*k*(3+m^2) := by
  have hp : 0 < m := by linarith
  have hb : m*(P+Q)^2 ≤ (2*m+1)^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+m by linarith)
    linear_combination sq_nonneg ((1+m)*P-m*Q) +
      (1+m)*(2*m+1)*p + m*(2*m+1)*q
  have ho : 0 ≤ 27*m^3+54*m^2+115*m-16 := by
    have : 0 ≤ 27*m^3+54*m^2 := by positivity
    linarith
  apply le_of_sq_le_sq _ (by have := k_pos; positivity)
  apply le_of_mul_le_mul_left _ hp
  refine hb.trans ?_
  rw [mul_pow, mul_pow (2 : ℝ), k_sq]
  linear_combination mul_nonneg (sq_nonneg (m-1)) ho / 16

theorem twoVariables {m n P Q : ℝ} (hm : -1 ≤ m) (hn : n ≤ 1)
    (p : P^2 = 4*m^2+1-4*m*n) (q : Q^2 = 4*(1+m)*(1+n)) :
    P + Q - k*(2*m^2-1) ≤ 7*k := by
  rcases le_total m (1/7) with h|h
  · linarith [small hm h hn p q]
  · linarith [large h p q]

end ModularTime.Undated

