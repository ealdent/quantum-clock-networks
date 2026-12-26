import ClockFlow.TwoModes

/-! Matching lower probability ratio, to vanishing relative error. -/
noncomputable section
namespace ClockFlow.Rare
open Real
variable {p q E s t v b r x y z u k m c H Z D : ℝ}
variable {f : ℝ}


namespace Model
variable (l : Model E s t H)
include l

theorem chord : (1-12*t)^2*(1+t) ≤ ((1-t-2*eps H)/(1+t))^2 := by
  have z := l.positive
  have k := l.little
  have j : (1-12*t)*(1+t) ≤ (1-t-2*eps H)/(1+t) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [l.heat,pow_nonneg z.le 3]
  have w : 0 ≤ 1-12*t := by linarith
  apply le_trans _ (pow_le_pow_left₀ (by positivity) j 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)

theorem paid : exp (-24*t) ≤ 1-12*t := by
  have t0 := l.positive
  have j := l.little
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (24*t))
    (show 0 ≤ 1-12*t by linarith)]

theorem credit : t ≤ size E := by
  have b := range l.large
  have i : 1 ≤ exp (E-1) := one_le_exp_iff.mpr (by linarith [l.large])
  have j : √(exp (E-1)) ≤ exp (E-1) := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  rw [size,le_div_iff₀ (by positivity)]
  linarith [l.tiny,mul_le_mul_of_nonneg_left j l.positive.le,l.large]

theorem credit_sq : (E-1)^2*t ≤ size E^2 := by
  have b := range l.large
  apply le_of_mul_le_mul_right _ b.positive
  rw [b.scale,mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left l.tiny (sq_nonneg (E-1)),l.large]

theorem attain (d : u^2=t) :
    exp (2*(target E-margin E))*front H s u ≤ back H s u := by
  have a : target E-margin E ≤ H-24*t := by
    have b := range l.large
    unfold margin
    nlinarith [l.credit,l.credit_sq,l.heavy,b.tiny,b.pos,b.large]
  have n := l.positive
  have w : exp (target E-margin E)*eps H ≤ 1-12*t := by
    rw [eps,← exp_add]
    exact (exp_le_exp.mpr (by linarith : target E-margin E+-H ≤ -24*t)).trans l.paid
  have p := eps_pos H
  have j := pow_le_pow_left₀ (by positivity) w 2
  rw [mul_pow,← exp_nat_mul] at j
  norm_num at j
  rw [l.pass d]
  apply le_trans _ (l.other d)
  linarith only [mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ t*(1+t)),
    mul_le_mul_of_nonneg_left l.chord n.le]

end Model

theorem lower (e : 64 ≤ E) :
    ∃ s H u, 0 ≤ s ∧ 0 ≤ H ∧
      cost H s u (source u)=E*weight (source u) ∧ 0 < front H s u ∧
      exp (2*(target E-margin E))*front H s u ≤ back H s u := by
  obtain ⟨s,l⟩ := choose e
  have w := eps_pos s
  have d := sq_sqrt w.le
  refine ⟨s,_,_,l.pos,?_,l.energy d,?_,l.attain d⟩
  · unfold depth
    positivity
  rw [l.pass d]
  have := eps_pos (depth (eps s))
  positivity

end ClockFlow.Rare
