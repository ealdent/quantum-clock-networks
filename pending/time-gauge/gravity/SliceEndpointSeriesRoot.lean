import SliceEndpointSeriesPrimitive
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The binomial power (1−x)^(−3/2) from its real coefficient recurrence -/
noncomputable section
namespace ADM.Slice.Endpoint
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

namespace Series

def slope (n : ℕ) := ((n:ℝ)+3/2) * c n

theorem recur (n : ℕ) : ((n:ℝ)+1)*c (n+1) = slope n := by
  rw [c,slope]
  field_simp

private theorem bound (n : ℕ) : 0 ≤ c n ∧ c n ≤ n+1 := by
  induction n with
  | zero => simp [c]
  | succ n ih =>
    rw [c]
    constructor
    · have := ih.1
      positivity
    · rw [div_le_iff₀ (by positivity)]
      push_cast
      exact (mul_le_mul_of_nonneg_left ih.2 (by positivity : 0 ≤ 2*(n:ℝ)+3)).trans
        (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])

theorem slope_sum (r : ℝ) (hr : |r| < 1) :
    Summable (fun n => slope n * r^n) := by
  have h : ‖|r|‖ < 1 := by simpa using hr
  have h0 := summable_geometric_of_norm_lt_one h
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 h
  apply Summable.of_norm_bounded (((h2.add (h1.mul_left 2)).add h0).mul_left 2)
  intro n
  have hc : 0 ≤ slope n := mul_nonneg (by positivity) (bound n).1
  simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hc,pow_one]
  have hp : slope n ≤ 2*((n:ℝ)^2+2*n+1) :=
    (mul_le_mul_of_nonneg_left (bound n).2
      (by positivity : 0 ≤ (n:ℝ)+3/2)).trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  exact (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ |r|^n)).trans_eq (by ring)

theorem c_series {x : ℝ} (hx : |x| < 1) :
    Summable (fun n => c n * x^n) ∧ HasDerivAt (value c) (value slope x) x :=
  primitive recur (by norm_num : (0:ℝ)<1)
    (fun r hr => slope_sum r (by simpa using hr)) (by simpa using hx)

theorem relation {x : ℝ} (hx : |x| < 1) :
    (1-x) * value slope x = 3/2 * value c x := by
  have hd : HasSum (fun n => slope n * x^n) (value slope x) := (slope_sum x hx).hasSum
  have hc : HasSum (fun n => c n * x^n) (value c x) := (c_series hx).1.hasSum
  have hn : HasSum (fun n : ℕ => (n:ℝ)*c n * x^n) (x * value slope x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
    convert hd.mul_left x using 1
    funext n
    rw [Nat.cast_add,Nat.cast_one,recur,pow_succ]
    ring
  have he : value slope x = x * value slope x + (3/2) * value c x := by
    apply hd.unique
    convert hn.add (hc.mul_left (3/2)) using 1
    funext n
    rw [slope]
    ring
  linarith only [he]

private theorem product_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun y => value c y * (Real.sqrt (1-y))^3) 0 x := by
  have hp : 0 < 1-x := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hx)
  have hr := (((hasDerivAt_id' x).const_sub 1).sqrt hp.ne').pow 3
  convert (c_series hx).2.mul hr using 1
  have hs := Real.sq_sqrt hp.le
  have hg := Real.sqrt_pos.mpr hp
  have hh : (Real.sqrt (1-x))^2 * value slope x = 3/2 * value c x := by
    rw [hs,relation hx]
  norm_num
  field_simp
  linear_combination -2 * Real.sqrt (1-x) * hh

theorem root_sum {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => c n * x^n) (1 / (Real.sqrt (1-x))^3) := by
  have hp : 0 < 1-x := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hx)
  have he : value c x * (Real.sqrt (1-x))^3 = 1 :=
    linear_unique (f:=fun y => value c y * (Real.sqrt (1-y))^3)
      (g:=fun _ => 1) (d:=fun _ => 0) (by norm_num : (0:ℝ)<1)
      (by simp [at_zero,c_zero])
      (fun y hy => product_deriv (by simpa using hy))
      (fun y _ => hasDerivAt_const _ _) (by simpa using hx)
  rw [← (eq_div_iff (by positivity : (Real.sqrt (1-x))^3 ≠ 0)).mpr he]
  exact (c_series hx).1.hasSum

#print axioms c_series
#print axioms relation
#print axioms root_sum
end Series
end ADM.Slice.Endpoint
