import ModularTime.AreaClockRoof

/-! A real three-reading clock. The pair conditions on the divided
Gram matrix miss an obstruction even if each adjacent pair has slack.
All forms below have unit diagonal before the common trace normalization. -/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real

def adjacent (r x y z : ℝ) := x^2 + y^2 + z^2 + 2*r*(x*y+y*z)

def positiveTriple (r : ℝ) := ∀ x y z, 0 ≤ adjacent r x y z

def positivePair (r : ℝ) := ∀ x y : ℝ, 0 ≤ x^2 + y^2 + 2*r*x*y

theorem triple_criterion (r : ℝ) : positiveTriple r ↔ 2*r^2 ≤ 1 := by
  constructor
  · intro h
    have hh := h (-r) 1 (-r)
    unfold adjacent at hh
    linarith
  · intro hr x y z
    rw [show adjacent r x y z = (x+r*y)^2+(z+r*y)^2+(1-2*r^2)*y^2 by
      unfold adjacent; ring]
    exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

theorem pair_criterion (r : ℝ) : positivePair r ↔ r^2 ≤ 1 := by
  constructor
  · intro h
    linarith only [h (-r) 1]
  · intro hr x y
    rw [show x^2+y^2+2*r*x*y = (x+r*y)^2+(1-r^2)*y^2 by ring]
    exact add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

def overlap := Real.exp (-(1:ℝ)/2)

theorem overlap_sq : overlap^2 ≤ 1/2 := by
  rw [overlap, sq, ← Real.exp_add, show -(1:ℝ)/2 + -1/2 = -1 by norm_num,
    Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith only [Real.add_one_le_exp 1])

theorem pair_trap (r : ℝ) (hr : 1 < 2*r^2) (hs : r^2 ≤ 1) :
    positiveTriple (r*overlap) ∧
    positivePair r ∧ positivePair 0 ∧ ¬positiveTriple r := by
  rw [triple_criterion, pair_criterion, pair_criterion, triple_criterion,
    mul_pow]
  refine ⟨?_,hs,by norm_num,not_le.mpr hr⟩
  have hm := mul_le_mul_of_nonneg_left overlap_sq (sq_nonneg r)
  linarith only [hm,hs]

theorem three_marks :
    positiveTriple (9/10*overlap) ∧
    positivePair (9/10) ∧ positivePair 0 ∧ ¬positiveTriple (9/10) :=
  pair_trap _ (by norm_num) (by norm_num)

end ModularTime.Gowdy.LocalClock
