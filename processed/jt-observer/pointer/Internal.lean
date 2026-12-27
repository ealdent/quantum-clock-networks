import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The finite reduction in README. Probability weights are unnormalized
   until the final success formula. The two group labels are observer
   bit one and zero within a fixed boost multiplicity. No time parameter. -/

noncomputable section
namespace Internal
open Real Finset

/-- A matrix element of a conserved comparator cannot join unequal
    real charges. Apply to real and imaginary parts independently. -/
theorem superselection (a b t : ℝ) (different : a ≠ b) (commute : a*t=t*b) :
    t=0 := by
  exact (mul_eq_zero.mp (show (a-b)*t=0 by linarith)).resolve_left (sub_ne_zero.mpr different)

/-- The plane rotation conserves probability for every real pair. -/
theorem plane (u v c s : ℝ) (hn : c^2+s^2=1) :
    (c*u+s*v)^2 + (c*v-s*u)^2 = u^2+v^2 := by
  linear_combination (u^2+v^2)*hn

/-- Wrong-bit amplitude in the optimal comparator. The triangle
    estimate uses the two Hilbert-Schmidt leakage bounds. -/
theorem optimum (u v c s m n z : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hw : u^2+v^2=1) (hr : c^2+s^2=1) (budget : s ≤ v)
    (hp : 0 ≤ m) (hP : 1-s^2 ≤ m^2)
    (hN : n^2 ≤ s^2) (triangle : v*m-u*n ≤ z) :
    1-z^2 ≤ (c*u+s*v)^2 := by
  have hmc : c ≤ m := by nlinarith only [hr,hP,hp,hc]
  have hns : n ≤ s := by nlinarith only [hN,hs]
  have huc : u ≤ c := by nlinarith only [hw,hr,sq_le_sq' (by linarith : -v ≤ s) budget,hu,hc]
  have prod : 0 ≤ c*v-s*u := by
    linarith only [mul_le_mul budget huc hu hv]
  have hz : c*v-s*u ≤ z := by
    linarith only [triangle,mul_le_mul_of_nonneg_left hmc hv,mul_le_mul_of_nonneg_left hns hu]
  linarith only [plane u v c s hr,hw,pow_le_pow_left₀ prod hz 2]

/-- Cost v² suffices for a certain yes within a block. -/
theorem saturation (u v : ℝ) (norm : u^2+v^2=1) :
    (u*u+v*v)^2=1 ∧ u*v-v*u=0 := by
  constructor
  · simp only [← pow_two,norm,one_pow]
  · ring

/-- Conversely, a certain yes requires leakage at least v², even
    when actual leakage exceeds one. The surviving component of the
    normalized zero direction is bounded below in squared norm. -/
theorem minimum_cost (u v t m n : ℝ) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hw : u^2+v^2=1) (hP : 1-t ≤ m^2) (hN : n^2 ≤ t)
    (hit : v*m ≤ u*n) : v^2 ≤ t := by
  have h := pow_le_pow_left₀ (mul_nonneg hv hm) hit 2
  rw [mul_pow,mul_pow] at h
  linarith only [h,mul_le_mul_of_nonneg_left hP (sq_nonneg v),
    mul_le_mul_of_nonneg_left hN (sq_nonneg u),congrArg (fun x => x*t) hw]

/-- One block's exact full string calibration error, summed over
    sharp calibrations. Two uniform vectors carry the rotation. -/
theorem string_cost (r q c : ℝ) (hr : 0<r) (hq : 0<q) :
    r * (1-(1-(1-c)/r)^2) + q * (1-(1-(1-c)/q)^2) =
    4*(1-c)-(1-c)^2*(1/r+1/q) := by
  field_simp
  ring

theorem string_bound (r q c : ℝ) (hr : 0<r) (hq : 0<q) (hc : 0≤c) :
    r * (1-(1-(1-c)/r)^2) + q * (1-(1-(1-c)/q)^2) ≤ 4 := by
  rw [string_cost r q c hr hq]
  have h : 0 ≤ (1-c)^2*(1/r+1/q) := by positivity
  linarith

/-- The number of slots is m+1. There are m nontrivial blocks.
    The summed two-sided probability cost to saturate is m. -/
theorem total_minimum (m : ℕ) :
    (∑ j ∈ range m, 2*((m:ℝ)-j)/((m:ℝ)+1)) = m := by
  have h : (∑ j ∈ range m, (j:ℝ))*2 = (m:ℝ)*((m:ℝ)-1) := by
    cases m with
    | zero => simp
    | succ k =>
      have u := sum_range_id_mul_two (k+1)
      rw [Nat.add_sub_cancel] at u
      have u' : (∑ j ∈ range (k+1), (j:ℝ))*2 = ((k:ℝ)+1)*k := by
        have hcast := congrArg (fun x : ℕ => (x:ℝ)) u
        push_cast at hcast
        exact hcast
      simpa using u'
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  field_simp
  linarith only [h]

/-- For any probability list indexed by Hamming weight, zero on the
    empty block, the unnormalized acceptance is at most 2^n-1. -/
theorem acceptance (n : ℕ) (p : ℕ → ℝ) (empty : p 0 = 0)
    (prob : ∀ k, p k ≤ 1) :
    (∑ k ∈ range (n+1), (n.choose k:ℝ)*p k) ≤ (2:ℝ)^n - 1 := by
  have eq : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← eq, sum_range_succ', sum_range_succ' (fun k => (n.choose k:ℝ)),empty]
  simp only [mul_zero, add_zero, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right]
  exact sum_le_sum (fun i _ => mul_le_of_le_one_right (by positivity) (prob _))

theorem attainable (n : ℕ) :
    (∑ k ∈ range (n+1), (n.choose k:ℝ)*(if k=0 then 0 else 1)) = (2:ℝ)^n - 1 := by
  have eq : (∑ k ∈ range (n+1), (n.choose k:ℝ)) = (2:ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [← eq, sum_range_succ', sum_range_succ' (fun k => (n.choose k:ℝ))]
  simp

theorem equal_priors (D v : ℝ) (h : 0<D) :
    (((1-v)/2 + v*((D-1)/D)) + 1/2)/2 =
      1/2 + v*(1/4-1/(2*D)) := by
  field_simp
  ring

#print axioms superselection
#print axioms plane
#print axioms optimum
#print axioms saturation
#print axioms minimum_cost
#print axioms string_cost
#print axioms string_bound
#print axioms total_minimum
#print axioms acceptance
#print axioms attainable
#print axioms equal_priors
end Internal

namespace Internal
/-- In principal-vector coordinates the input and desired projectors
    have rays (1,0) and (c,s). Their sum bounds the loss of overlap
    of a real plane vector (a,b) with its rotation. Apply independently
    to real and imaginary parts for complex coordinates. -/
theorem rotation_bound (a b c s : ℝ) (hc : 0≤c) (h : c^2+s^2=1) :
    (1-c)*(a^2+b^2) ≤ a^2+(c*a+s*b)^2 := by
  have r : a^2+(c*a+s*b)^2 - (1-c)*(a^2+b^2)
      = c/2*((a+c*a+s*b)^2+(s*a+b-c*b)^2) := by
    linear_combination (b^2-c/2*(a^2+b^2))*h
  have hl : 0 ≤ c/2*((a+c*a+s*b)^2+(s*a+b-c*b)^2) := by positivity
  linarith

theorem least_display (r d t w : ℝ) (hd : 0<d) (hr : 1≤r) (rd : r≤d)
    (hw : 0≤w) (small : r ≤ w^2*d)
    (low : r*d ≤ t^2) (hi : (t-1)^2 ≤ r*d) (ht : 1 ≤ t) :
    t ≤ 2*w*d ∧ r ≤ w*t := by
  have a : r*r ≤ w^2*d*r := mul_le_mul_of_nonneg_right small (by linarith)
  have b : r^2 ≤ (w*t)^2 := by
    linarith only [a,mul_le_mul_of_nonneg_left low (sq_nonneg w)]
  have c : r ≤ w*t := by nlinarith only [b,show 0≤w*t by positivity,hr]
  have e : (t-1)^2 ≤ (w*d)^2 := by
    linarith only [hi,mul_le_mul_of_nonneg_right small hd.le]
  have et : t-1 ≤ w*d := by nlinarith only [e,ht,mul_nonneg hw hd.le]
  have yy : (w*d)^2 ≥ r^2 := by
    linarith only [a,mul_le_mul_of_nonneg_left rd (show 0 ≤ w^2*d by positivity)]
  have y : 1 ≤ w*d := by nlinarith only [yy,hr,mul_nonneg hw hd.le]
  exact ⟨by linarith,c⟩
#print axioms rotation_bound
#print axioms least_display
end Internal
