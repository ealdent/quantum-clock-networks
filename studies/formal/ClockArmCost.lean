import Formal.ClockLayerSum

/-!
The two child terms at each level are exactly the physical write
costs on that legal component. The rest of the raw basis costs a
nonnegative amount.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle OrderBell

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable (t : ZMod n) (u : Rows n → ℂ)
def delta (k a : ℕ) := u (rowAt t k a) - u (blank _ _)

theorem select (z : Rows n) (f : Rows n → ℝ) :
    (∑ x, if x = z then f x else 0) = f z := by
  rw [sum_eq_single z]
  · exact if_pos rfl
  · exact fun x _ h => if_neg h
  simp

theorem pay {k a : ℕ} (p : k < n) (h : a < k) :
    charge t u (rowAt t k a) =
      if k+1 < n then rise (delta t u) k a else 0 := by
  by_cases b : k+1 < n
  · have y (j : Rows n) :
        upward t u (rowAt t k a) j =
          (if j = rowAt t (k+1) a then Complex.normSq (u j - u (rowAt t k a)) else 0) +
          (if j = rowAt t (k+1) (a+1) then Complex.normSq (u j - u (rowAt t k a)) else 0) := by
      rw [upward]
      by_cases r : j = rowAt t (k+1) a
      · subst j; simp [options t p h,b,apart t b h]
      simp [options t p h,b,r]
    simp only [charge,y,sum_add_distrib,select,if_true,b,rise,delta,
      sub_sub_sub_cancel_right]
  rw [if_neg b,charge]
  exact sum_eq_zero fun j _ => if_neg (fun r => b ((options t p h j).mp r).1)

theorem write_sum : labor t u = total (delta t u) (n-1) := by
  have init : charge t u (blank _ _) = Complex.normSq (delta t u 1 0) := by
    simp only [charge,upward,only_first,delta,select]
  rw [labor,over,init,total]
  congr 1
  have z : n = n-1+1 := by have h := Fact.out (p:=2 < n); omega
  conv_lhs => arg 1; rw [z]
  rw [sum_range_succ]
  have e : (∑ i ∈ range (n-1), charge t u (rowAt t (n-1) i)) = 0 := by
    refine sum_eq_zero fun i h => ?_
    rw [pay t u (by omega) (mem_range.mp h),if_neg (by omega)]
  rw [e,add_zero]
  refine sum_congr rfl fun k h => sum_congr rfl fun i a => ?_
  have m := mem_range.mp h
  rw [pay t u (by omega) (mem_range.mp a),if_pos (by omega)]

variable (v : State (graph n) Unit → ℂ)
theorem upper_cost :
    total (delta t (fun x => v (t,x))) (n-1) ≤ within (fixed (graph n)) v t := by
  rw [← write_sum,expense,labor]
  refine sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  exact charge_nn ..

theorem mean_bound :
    (∑ x, if Valid (fixed (graph n)) t x then
        Complex.normSq (v (t,x) - top v t) else 0) ≤
      scale n * within (fixed (graph n)) v t := by
  have hn : 2 < n := Fact.out
  rw [over,top,sub_self,map_zero,zero_add]
  exact (triangle (delta t (fun x => v (t,x))) hn).trans
    (mul_le_mul_of_nonneg_left (upper_cost t v) (zero_le_one.trans (scale_ge hn)))

end ClockNetwork.Layer
