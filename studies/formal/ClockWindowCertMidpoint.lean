import Formal.ClockWindowCertConvert

/-!
The midpoint algorithm uses no division. After i rounds of adjacent
sums each entry contains binomial multiples of its original neighbors.
Multiplication by 2^(n-i) gives every output the same scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

def cascade (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => a j
  | i+1, j => cascade a i j + cascade a i (j+1)

theorem cascade_sum (a : ℕ → ℝ) (i j : ℕ) :
    cascade a i j = ∑ k ∈ range (i+1), (i.choose k : ℝ) * a (j+k) := by
  induction i generalizing j with
  | zero => simp [cascade]
  | succ i ih =>
    rw [cascade,ih,ih,add_comm (∑ _ ∈ _, _),sum_range_succ' _ (i+1)]
    simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib]
    have d (k : ℕ) : j+1+k = j+(k+1) := by omega
    simp_rw [d]
    rw [add_assoc]
    congr 1
    rw [sum_range_succ']
    simp
    rw [sum_range_succ _ i]
    simp

def firstHalf (n : ℕ) (a : ℕ → ℝ) (i : ℕ) := 2^(n-i) * cascade a i 0

def reverse (n : ℕ) (a : ℕ → ℝ) (i : ℕ) := a (n-i)

def secondHalf (n : ℕ) (a : ℕ → ℝ) := reverse n (firstHalf n (reverse n a))

theorem extend {i n : ℕ} (h : i ≤ n) (a : ℕ → ℝ) :
    cascade a i 0 = ∑ k ∈ range (n+1), (i.choose k : ℝ) * a k := by
  simp only [cascade_sum,zero_add]
  refine sum_subset (range_mono (Nat.succ_le_succ h)) ?_
  intro k _ j
  have q : i < k := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr j))
  simp [Nat.choose_eq_zero_of_lt q]

theorem reverse_value (n : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    bern n (reverse n a) t = bern n a (1-t) := by
  unfold bern
  rw [← sum_range_reflect _ (n+1)]
  apply sum_congr rfl
  intro i u
  have q := Nat.le_of_lt_succ (mem_range.mp u)
  simp only [basis,reverse,Nat.add_sub_cancel,Nat.sub_sub_self q,Nat.choose_symm q,
    sub_sub_cancel]
  ring

end ClockNetwork.WindowCert
