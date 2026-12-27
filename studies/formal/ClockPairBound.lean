import Formal.ClockPairFit
import Formal.ClockOrderLimit

/-!
Uniform finite-size stability of the order Bell test above the ground
space, without phase alignment round the whole color orbit.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped Real
omit [NeZero n] [Fact (2 < n)] [NeZero q] in
theorem loss_sum {a b z d t : ℝ}
    (h : a^2 ≤ 4*d) (k : b^2 ≤ 4*d) (nz : 0 ≤ z)
    (p : z ≤ 4*(t-d)) (r : t ≤ 1/4) :
    (√2*(a+b-z))^2 ≤ 32*t := by
  have u : (a+b)^2 ≤ 16*d := by nlinarith [sq_nonneg (a-b)]
  have l : d ≤ t := by linarith
  have c : z-2*(a+b) ≤ 4 := by nlinarith [sq_nonneg (a+b+2)]
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right c nz]

variable (e : (n:ZMod q) ≠ 0) (S : Split n) (u : Wave n q)

def reading := Bell.score (setup S equalAxes) (OrderBell.attach u)
def scaled := scale n * Wall.energy (fixed (graph n)) u

theorem reading_eq :
    reading S u = √2 * (signs S (attach u) + overlap S (attach u)) := by
  rw [reading,OrderBell.score,equalAxes]; dsimp; ring

omit [NeZero n] [Fact (2 < n)] in
theorem reference : signal n = √2 * (zzRate n + xxRate n) := by
  rw [← OrderBell.value,equalAxes]; dsimp; ring

include e
theorem fits : weight (u - fill (Wall.seeds u)) +
    Circle.multiplicity n * Wall.kinetic (Wall.seeds u) ≤ scaled u := by
  have h : 2 < n := Fact.out
  have b : Circle.multiplicity n ≤ scale n :=
    le_mul_of_one_le_right (multiplicity_pos _).le (one_le (by omega))
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right b (Readout.positive _)))
    (fit e u)

theorem robust (p : weight u = 1) (r : scaled u ≤ 1/4) :
    (reading S u - signal n)^2 ≤ 32 * scaled u := by
  have f := fits e u
  let w := Wall.seeds u
  have m : 0 ≤ Circle.multiplicity n * Wall.kinetic w :=
    mul_nonneg (multiplicity_pos n).le (Readout.positive _)
  have l : 1/4 ≤ weight (fill w) := by
    have h := two_vectors u (fill w)
    change weight (u - fill w) + Circle.multiplicity n * Wall.kinetic w ≤ scaled u at f
    linarith
  obtain ⟨z,x,a,b,d,k,h⟩ := adjusted e S u w p l
  have u1 : z ≤ 4 * (scaled u - weight (u-fill w)) :=
    k.trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr f) (by norm_num))
  have r1 := loss_sum a b d u1 r
  rw [reading_eq,reference]
  rw [h] at r1
  convert r1 using 1
  ring

end ClockNetwork.Layer
