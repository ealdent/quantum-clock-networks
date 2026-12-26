import Formal.ClockEventRegular

/-!
The difference matrix sends a uniform vector to a
sum of row and column deviations. Testing against a
pattern with zero row and column sums removes both
marginal terms exactly.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Event
open Readout Resonance Register Offset Universal Tolerance

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

variable (L : Model d X Y) (f : Choice d → ℝ)
def firstSum (j : ZMod d) := ∑ i, f (i,j)
def secondSum (i : ZMod d) := ∑ j, f (i,j)

theorem summed (q : Choice d) :
    ∑ w, amount L f q w =
      Tolerance.gain L * (firstSum f q.2 + secondSum f q.1) - 2*L.a*f q := by
  have j (w : Choice d) : amount L f q w = Tolerance.gain L *
      ((if w.1=q.1 then f w-f q else 0) + (if w.2=q.2 then f w-f q else 0)) := by
    by_cases x : w.1=q.1 <;> by_cases y : w.2=q.2
    · simp [Prod.ext x y,amount]
    all_goals simp [amount,adjacent,x,y]
  have e : (∑ w : Choice d, if w.1=q.1 then f w-f q else 0) =
      secondSum f q.1 - (d:ℝ)*f q := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [secondSum,sum_sub_distrib,ZMod.card]
  have k : (∑ w : Choice d, if w.2=q.2 then f w-f q else 0) =
      firstSum f q.2 - (d:ℝ)*f q := by
    rw [Fintype.sum_prod_type]
    simp [firstSum,sum_sub_distrib,ZMod.card]
  simp only [j,← mul_sum,sum_add_distrib,e,k,Tolerance.gain]
  have p := pos_d (d:=d)
  field_simp
  ring

theorem cancel (u : Choice d → ℝ) (g : regular u 0) :
    ∑ q, u q * ∑ w, amount L f q w = -(2*L.a)*(∑ q, u q * f q) := by
  have a : ∑ q, u q * firstSum f q.2 = 0 := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [← sum_mul,g.1,mul_zero,zero_mul,sum_const_zero]
  have z : ∑ q, u q * secondSum f q.1 = 0 := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,g.2,mul_zero,zero_mul,sum_const_zero]
  have e (q : Choice d) : u q * ∑ w, amount L f q w =
      Tolerance.gain L * (u q * firstSum f q.2 + u q * secondSum f q.1) -
      2*L.a*(u q*f q) := by rw [summed];ring
  simp only [e,sum_sub_distrib,← mul_sum,sum_add_distrib,a,z]
  ring

end ClockNetwork.Event
