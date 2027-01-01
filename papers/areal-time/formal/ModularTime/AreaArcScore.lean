import ModularTime.AreaArcProjection
import ModularTime.AreaSharpAverage

/-! Packet arrays. The projected score uses a whole-doublet
coefficient proportional to the column power, with a unit leading
occupation coefficient when the column sums approach one. -/
noncomputable section
namespace ModularTime.Gowdy.Arc
open Real Finset
set_option maxHeartbeats 1250000

variable {I J : Type*} [Fintype I] [Fintype J]
variable {m q a e H c S : ℝ}

def powers (h : J → I → ℝ) (k : I) := ∑ j, (h j k)^2

theorem total (h : J → I → ℝ) (hn : ∀ j, ∑ k, (h j k)^2 = 1) :
    ∑ k, powers h k = (Fintype.card J:ℝ) := by
  unfold powers
  rw [sum_comm]
  simp [hn]

theorem transpose (h : J → I → ℝ) (x : I → ℝ) :
    ∑ j, ∑ k, (h j k)^2*x k = ∑ k, powers h k*x k := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => (sum_mul _ _ _).symm)

theorem column_control (h : J → I → ℝ) (x : I → ℝ)
    (hx : ∀ k, 0 ≤ x k) (hp : ∀ k, powers h k ≤ 1+e) :
    (∑ k, powers h k ^ 2 * x k) ≤ (1+e)*∑ k, powers h k*x k := by
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hp k)
    (sum_nonneg (fun _ _ => sq_nonneg _))) (hx k)

theorem response (h : J → I → ℝ) (x z : I → ℝ) (v : ℝ)
    (b : I → ℝ) (hb : ∀ k, |z k-v/2*x k| ≤ b k) :
    |(∑ j, ∑ k, (h j k)^2*z k)-v/2*(∑ k, powers h k*x k)| ≤ ∑ k, powers h k*b k := by
  rw [transpose,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k _
  have hk : 0 ≤ powers h k := sum_nonneg (fun _ _ => sq_nonneg _)
  rw [mul_left_comm (v/2),← mul_sub,abs_mul,abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left (hb k) hk

theorem weight_control (k x : I → ℝ) (b : J → I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, (∑ j, b j i) ≤ c*k i) :
    (∑ j, ∑ i, b j i*x i) ≤ c*∑ i, k i*x i := by
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw i) (hx i)

theorem variance (m q a E u : ℝ) (h1 : m*q^2 ≤ 1) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (h2 : q*a ≤ 1) (h3 : q*u ≤ E) (he : 0 ≤ E) :
    q^2*(m+a*u) ≤ 1+E := by
  linarith only [h1,mul_le_mul_of_nonneg_left h3 (mul_nonneg hq ha),
    mul_le_mul_of_nonneg_right h2 he]

theorem commutator (hu : m*q^2 ≤ 1)
    (h : 0 ≤ H) : m*(q/S)^2*H ≤ H/S^2 := by
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left h hu) (sq_nonneg _)

theorem leading (w k e : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hk : ∀ i, 0 < k i) (he : ∀ i, 0 ≤ e i)
    (hp : ∀ i, w i ≤ 1+c) :
    (∑ i, w i*√(e i))^2 ≤ ((1+c)*∑ i, w i/k i)*(∑ i, k i*e i) := by
  have hh := Design.weighted_Cauchy w (fun i => √(e i)) hk
  simp only [Real.sq_sqrt (he _)] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg (fun i _ => mul_nonneg (hk i).le (he i)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_div_assoc,sq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hp i) (hw i)) (hk i).le

end ModularTime.Gowdy.Arc
