import Formal.ClockWitnessTangent

/-!
The supporting line at parameter zero is horizontal.
It gives exactly three quarters for every even number
of ticks and a small explicit correction for odd sizes.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {d : ℕ} [NeZero d]

theorem linear_sum (n : ℕ) :
    ∑ i ∈ range n, (i:ℝ) = (n:ℝ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ];ring

omit [NeZero d] in
theorem larger (i : ℕ) (hi : i < d) :
    (max i (d-i):ℕ) = (i:ℝ) + if i < (d+1)/2 then (d:ℝ)-2*i else (0:ℝ) := by
  split
  · rw [max_eq_right (by omega : i ≤ d-i),Nat.cast_sub hi.le];ring
  · rw [max_eq_left (by omega : d-i ≤ i),add_zero]

theorem counted (m : ℕ) (h : m = (d+1)/2) :
    (∑ q : ZMod d, (count q:ℝ)) = (d:ℝ)*(d-1)/2 + m*(d-m+1:ℝ) := by
  have r : (range d).filter (fun i => i < m) = range m := by
    ext i;simp only [mem_filter,mem_range];omega
  unfold count
  rw [index_sum (fun i => ((max i (d-i):ℕ):ℝ))]
  calc
    _ = ∑ i ∈ range d, ((i:ℝ) + if i < m then (d:ℝ)-2*i else (0:ℝ)) := by
      exact sum_congr rfl fun i hi => h.symm ▸ larger i (mem_range.mp hi)
    _ = _ := by
      rw [sum_add_distrib,← sum_filter,r,sum_sub_distrib,← mul_sum,sum_const,card_range,
        nsmul_eq_mul,linear_sum,linear_sum];ring

theorem horizontal :
    factor d 0 = (∑ q : ZMod d, (count q:ℝ)) / (d:ℝ)^2 := by
  simp only [factor,inverseMean,price,zero_mul,add_zero,inv_inv,capacity,← sum_div]
  ring

theorem even_ticks (h : Even d) : factor d 0 = 3/4 := by
  obtain ⟨m,hm⟩ := h
  rw [horizontal,counted m (by omega)]
  have k : (d:ℝ) = (m:ℝ)+m := by exact_mod_cast hm
  have g : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp;rw [k];ring

theorem odd_ticks (h : Odd d) : factor d 0 = 3/4 + 1/(4*(d:ℝ)^2) := by
  obtain ⟨m,hm⟩ := h
  rw [horizontal,counted (m+1) (by omega),Nat.cast_succ]
  have k : (d:ℝ) = 2*(m:ℝ)+1 := by exact_mod_cast hm
  have g : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  field_simp;rw [k];ring

end ClockNetwork.Witness
