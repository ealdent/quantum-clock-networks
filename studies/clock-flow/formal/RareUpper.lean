import ClockFlow.TiltShape

/-! A finite upper bound with additive error tending to zero in
the logarithm, so it also gives relative error tending to zero. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}

namespace Mode
variable (a : Mode p q H b r f k c m y D E Z v)
include a

theorem penalty : (k^2-4)^2 ≤ 80*v := by
  have h := a.shapes.1
  have d := a.tr.one
  have t := a.ran.tiny
  have u := a.ran.pos
  have j : k+2 ≤ 5 := by linarith [(abs_le.mp h).2]
  have g : |k^2-4| ≤ 48*v*5 := by
    rw [show k^2-4=(k-2)*(k+2) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ k+2)]
    exact mul_le_mul h j (by linarith) (by positivity)
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) g 2).trans
  nlinarith

theorem gain : log y ≤ 2*D*m+410*v := by
  have l : (y-1)*k^2 ≤ 2*(y^2-1)+10*v := by
    linarith only [sq_nonneg (4*(y-1)-(k^2-4)),a.penalty]
  have u : r ≤ c := a.tr.unit.trans a.tr.b_le
  have v0 := a.ran.pos
  apply (log_le_sub_one_of_pos a.tr.volume).trans
  apply le_of_mul_le_mul_right _ a.tr.cpos
  rw [add_mul,mul_assoc (2*D),mul_comm m c,a.tr.inv,mul_one]
  have j := mul_le_mul_of_nonneg_right l a.tr.rpos.le
  rw [mul_assoc,a.tr.angle] at j
  linarith only [j,a.forward,mul_le_mul_of_nonneg_right u v0.le]

theorem rate : p*m ≤ (Z+E+1)/4+2*(E+2)*v+3*v^2 := by
  have r' := mul_le_mul_of_nonneg_left (a.tr.refined a.light) a.tr.pos
  have b := (balance a.tr.pos a.sum a.ran.base).1
  have t : q ≤ E := by linarith [a.sum,a.tr.pos]
  have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (show 0 ≤ q+2 by linarith [a.tr.nonneg]) (show q+2 ≤ E+2 by linarith) 2) (eps_pos q).le
  have i := mul_le_mul a.split.2.2 (j.trans a.fine)
    (mul_nonneg (sq_nonneg _) (eps_pos q).le) (by norm_num : (0:ℝ) ≤ 2)
  have g : p*(q+2) ≤ E+1+6*v*(E+2) := by
    have u := a.ran.pos
    have w := mul_le_mul_of_nonneg_right (abs_le.mp a.split.1).2
      (show 0 ≤ q+1 by linarith [a.tr.nonneg])
    linarith only [a.sum,w,mul_le_mul_of_nonneg_left (show q+1 ≤ E+2 by linarith) u.le]
  linarith only [r',b,i,g,mul_nonneg (show 0 ≤ E+2 by linarith [a.ran.large]) a.ran.pos.le]

theorem total : H+log y ≤ (Z+E+1)/4+1000*(E+2)*v := by
  have u := a.ran.pos
  nlinarith [a.gain,a.expense,a.rate,a.ran.tiny,a.ran.large]

end Mode

theorem upper (a : Trial p q H b r f k c m y D) (h : 64 ≤ E) (w : p+q ≤ E) :
    H+log y ≤ target E+margin E := by
  have g := range h
  by_cases l : exp (E-1)/4 ≤ H+E
  · have n : Trial (E-q) q H b r f k c m y D :=
      ⟨a.toTurn,by linarith [a.pos],a.volume,a.ceiling,a.distance,
        fun i => by linarith [a.energy i],a.reverse⟩
    exact Mode.total ⟨n,g,by ring,l⟩
  have z := g.pos
  unfold target margin
  nlinarith [a.log_le,a.pos]

end ClockFlow.Rare
