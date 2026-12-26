import ClockFlow.SplitEnergy

/-! Rigidity of the B-weight near the upper envelope. The normalized
second heat moment forces a nearly extremal two-direction geometry. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}
variable (a : Mode p q H b r f k c m y D E Z v)
include a

namespace Mode

theorem short : (E+1)*eps q ≤ 3*v^2 := by
  have p : E+1 ≤ (E+2)^2 := by nlinarith [a.ran.large]
  exact (mul_le_mul_of_nonneg_right p (eps_pos _).le).trans a.fine

theorem overlap : c ≤ 8*eps q ∧ c-4*eps q ≤ 192*v^2*eps q := by
  have k := mul_le_mul_of_nonneg_right a.close a.tr.cpos.le
  rw [mul_comm m,a.tr.inv] at k
  have t := mul_le_mul_of_nonneg_right k (eps_pos q).le
  have i : c ≤ 4*eps q + 8*((E+1)*eps q)*c := by
    linarith only [t,congrArg (fun s => s*c) (recover q)]
  have u : (E+1)*eps q ≤ 1/16 := by nlinarith [a.short,a.ran.pos,a.ran.tiny]
  have g : c ≤ 8*eps q := by
    linarith only [i,mul_le_mul_of_nonneg_right u a.tr.cpos.le]
  exact ⟨g,by linarith only [i,mul_le_mul a.short g a.tr.cpos.le (by positivity : 0 ≤ 3*v^2)]⟩

theorem middle : eps q ≤ 8*r := by
  have g := a.tr.angle
  have j : b^2 = c*r := by rw [← a.tr.scale,← g,mul_pow]; ring
  apply le_of_mul_le_mul_left _ (eps_pos q)
  linarith only [pow_le_pow_left₀ (eps_pos q).le a.tr.jensen 2,j,
    mul_le_mul_of_nonneg_right a.overlap.1 a.tr.rpos.le]

theorem cost : (q+1)*eps q*b ≤ 24*v^2*eps q := by
  have t : q+1 ≤ E+1 := by linarith [a.sum,a.tr.pos]
  have h := (mul_le_mul_of_nonneg_right t (eps_pos q).le).trans a.short
  linarith only [mul_le_mul h (a.tr.b_le.trans a.overlap.1) a.tr.bpos.le
    (by positivity : 0 ≤ 3*v^2)]

theorem shapes : |k-2| ≤ 48*v ∧ f ≤ 768*v^2*r := by
  have t : r*(k-2)^2 ≤ 288*v^2*eps q := by
    linarith only [a.tr.coarse,a.cost,a.overlap.2,a.tr.square 1]
  have u : f ≤ 96*v^2*eps q := by
    linarith only [a.tr.third,a.cost,a.overlap.2,a.tr.square 1,
      mul_nonneg a.tr.rpos.le (sq_nonneg (k-2*1))]
  have g := mul_le_mul_of_nonneg_left a.middle (sq_nonneg v)
  refine ⟨?_,by linarith only [g,u]⟩
  have j := a.ran.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ a.tr.rpos
  linarith only [t,g]

theorem extra : eps H ≤ 8*v^2*r := by
  have h : eps H * exp q ≤ v^2 := by
    have l : q ≤ E := by linarith [a.tr.pos,a.sum]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr l) (eps_pos H).le).trans
      (a.ran.scale_tail a.high)
  have d := mul_le_mul h a.middle (eps_pos q).le (sq_nonneg _)
  linarith only [d,congrArg (fun t => eps H*t) (recover q)]

theorem forward : y^2*r ≤ (1+200*v)*r+D := by
  have t : 1 ≤ k := a.tr.one
  have l := (abs_le.mp a.shapes.1).2
  have g : k ≤ 3 := by linarith [a.ran.tiny]
  have v0 := a.ran.pos
  have u := a.ran.tiny
  have p : (k-1)^2 ≤ 1+100*v := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ k-1) (by linarith : k-1 ≤ 1+48*v) 2]
  have w := mul_le_mul_of_nonneg_right p a.tr.rpos.le
  have i := mul_le_mul_of_nonneg_right g (eps_pos H).le
  have j : 800*v^2 ≤ 100*v := by nlinarith
  linarith only [i,w,mul_le_mul_of_nonneg_right j a.tr.rpos.le,a.extra,a.shapes.2,a.tr.reverse]

end Mode
end ClockFlow.Rare
