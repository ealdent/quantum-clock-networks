import ClockFlow.Forecast

/-! Quantitative bound on the number of profitable forecasts. A
reciprocal potential improves a direct square-sum count to 1/ε. -/
noncomputable section
namespace ClockFlow.Prediction

theorem reciprocal {D E H s r : ℝ} (p : 0 < D) (w : D+r*s^2 ≤ E)
    (h : 0 ≤ H) (a : 0 ≤ s) (u : s ≤ H) (b : D ≤ 5/4*H*s)
    (l : 0 < r) (m : r ≤ 1) :
    3*H^2/E+r ≤ 3*H^2/D := by
  have t : D+r*s^2 ≤ 9/4*H*s := by
    linarith only [b,mul_le_mul_of_nonneg_right u a,mul_le_of_le_one_left (sq_nonneg s) m]
  have k : D*(D+r*s^2) ≤ 3*H^2*s^2 := by
    apply (mul_le_mul b t (by positivity) (by positivity)).trans
    nlinarith only [sq_nonneg (H*s)]
  apply le_trans (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) w) le_rfl)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left k l.le]

namespace Family
open Mirror Module Submodule
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

def loss (i : ι) (t : ℝ) (m : ℕ) := ‖H.v i 0‖^2*t-H.budget m i
def reserve (i : ι) (t : ℝ) (m : ℕ) := 3*(‖H.v i 0‖^2)^2/H.loss i t m

variable {H} {i : ι} {t : ℝ} (o : H.stable i)
include o

theorem stable.dec (t : ℝ) : Monotone (H.loss i t) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [loss,loss]
  linarith [o.spend n,mul_nonneg (sq_nonneg (1-q)) (sq_nonneg (H.excess n i))]

theorem stable.cost (m : ℕ) : H.excess m i ≤ ‖H.v i 0‖^2 := by
  rw [pow_two]
  exact (o.upper m).trans (mul_le_mul_of_nonneg_right (H.fit_le m i) (norm_nonneg _))

theorem stable.profit {n m : ℕ} (d : m+1 = 2*n) (r : t ≤ H.score n i) :
    H.loss i t m ≤ 5/4*‖H.v i 0‖^2 * H.excess m i := by
  have u := mul_le_mul_of_nonneg_left (r.trans (H.score_bound d i)) (sq_nonneg ‖H.v i 0‖)
  have a : q*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (q-1/2)]
  unfold loss budget
  linarith only [u,mul_le_mul_of_nonneg_right a (sq_nonneg (H.excess m i)),
    mul_le_mul_of_nonneg_right (o.cost m) (H.excess_pos m i)]

theorem stable.debit {n m : ℕ} (d : m+1 = 2*n) (r : t ≤ H.score n i)
    (p : 0 < H.loss i t m) :
    H.reserve i t (m+1)+(1-q)^2 ≤ H.reserve i t m := by
  apply reciprocal p (s := H.excess m i) _ (sq_nonneg _) (H.excess_pos m i)
    (o.cost m) (o.profit d r) (pow_pos (sub_pos.mpr H.small) _) _
  · rw [loss,loss]
    linarith [o.spend m]
  exact pow_le_one₀ (sub_nonneg.mpr H.small.le) (sub_le_self _ H.pos.le)

end Family
end ClockFlow.Prediction
