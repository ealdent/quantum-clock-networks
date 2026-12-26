import ClockFlow.LargeBudget

/-! Every candidate near the predicted ratio spends about one
unit of energy on P, no matter how large the total budget. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

theorem Trial.log_le (a : Trial p q H b r f k c m y D) : log y ≤ q := by
  rw [log_le_iff_le_exp a.volume]
  have t : (y*b)^2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left a.sq (sq_nonneg _)).trans a.ceiling
  apply le_of_mul_le_mul_left _ (eps_pos q)
  rw [recover]
  linarith only [mul_le_mul_of_nonneg_right a.jensen a.volume.le,sq_nonneg (y*b-1),t]

structure Mode (p q H b r f k c m y D E Z v : ℝ) where
  tr : Trial p q H b r f k c m y D
  ran : Range E Z v
  sum : p+q=E
  high : Z/4 ≤ H+E

namespace Mode
variable (a : Mode p q H b r f k c m y D E Z v)
include a

theorem tail : eps H*m ≤ v^2 := by
  have q' : q ≤ E := by linarith [a.sum,a.tr.pos]
  exact (mul_le_mul_of_nonneg_left (a.tr.growth.trans (exp_le_exp.mpr q')) (eps_pos H).le).trans
    (a.ran.scale_tail a.high)

theorem expense : H+2*D*m ≤ p*m+5*v^2 := by
  have s := mul_le_mul_of_nonneg_right (a.tr.energy (a.ran.high a.high).1) a.tr.mpos.le
  rw [add_mul,mul_assoc H,a.tr.inv,mul_one] at s
  linarith only [s,a.tail]

theorem floor : Z/4-E-1 ≤ p*m := by
  have s := mul_nonneg a.tr.distance a.tr.mpos.le
  nlinarith [a.expense,a.high,a.ran.tiny,a.ran.pos]

theorem near : Z-p*exp q ≤ 4*(E+2)^2 := by
  have t := mul_le_mul_of_nonneg_left a.tr.rough a.tr.pos
  have d := a.sum
  have l : p ≤ E := by linarith [a.tr.nonneg]
  have h : q ≤ E := by linarith [a.tr.pos]
  nlinarith [a.floor,mul_le_mul l (add_le_add_left h 1)
    (by linarith [a.tr.nonneg]) (by linarith [a.ran.large] : 0 ≤ E),a.ran.large]

theorem split : |p-1| ≤ 6*v ∧ 1/2 ≤ p ∧ p ≤ 2 := by
  have u := (balance a.tr.pos a.sum a.ran.base).2
  have j := u.trans (mul_le_mul_of_nonneg_left a.near (sq_nonneg _))
  rw [← a.ran.scale] at j
  have h : |p-1| ≤ (p+1)*2*v := by
    have e : |p-1|^2 ≤ ((p+1)*2*v)^2 := by
      apply le_of_mul_le_mul_right _ a.ran.positive
      rw [sq_abs]
      linarith only [j]
    have o := a.tr.pos
    have v0 := a.ran.pos
    exact le_of_sq_le_sq e (by positivity)
  have b := a.ran.tiny
  have y := a.ran.pos
  have i := a.tr.pos
  obtain ⟨r,s⟩ := abs_le.mp h
  have f : p ≤ 2 := by nlinarith
  exact ⟨by nlinarith,by nlinarith,f⟩

theorem cheap : eps q*Z ≤ 3 := by
  rw [a.ran.base,eps,← exp_add]
  have h : -q+(E-1) ≤ 1/2 := by linarith [a.sum,(abs_le.mp a.split.1).2,a.ran.tiny]
  apply (exp_le_exp.mpr h).trans
  have t := add_one_le_exp (-(1/2:ℝ))
  rw [exp_neg] at t
  have l := mul_le_mul_of_nonneg_right t (exp_pos (1/2)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at l
  linarith

theorem fine : (E+2)^2 * eps q ≤ 3*v^2 := by
  rw [← a.ran.scale]
  linarith only [mul_le_mul_of_nonneg_right a.cheap (sq_nonneg v)]

theorem light : (q+1)*eps q ≤ 1/16 := by
  have b : q+1 ≤ (E+2)^2 := by nlinarith [a.sum,a.tr.pos,a.ran.large]
  have t := mul_le_mul_of_nonneg_right b (eps_pos q).le
  nlinarith [a.ran.pos,a.ran.tiny,a.fine]

theorem close : exp q/4-2*(E+1) ≤ m := by
  apply le_of_mul_le_mul_left _ (by linarith [a.split.2.1] : 0 < p)
  linarith only [a.floor,(balance a.tr.pos a.sum a.ran.base).1,
    mul_le_mul_of_nonneg_right a.split.2.1 (by linarith [a.ran.large] : 0 ≤ E+1)]

end Mode
end ClockFlow.Rare
