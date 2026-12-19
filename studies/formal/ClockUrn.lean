import Formal.ClockStair

/-!
At a layer with k parents, child i receives weight k−i from
parent i and i from parent i−1. The transported distribution on
the next layer is uniform.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Layer
open Token Circle

theorem split_weight (f : ℕ → ℝ) (k : ℕ) :
    (k:ℝ) * ∑ i ∈ range (k+1), f i =
      ∑ i ∈ range k, (((k:ℝ)-i)*f i + ((i:ℝ)+1)*f (i+1)) := by
  rw [sum_range_succ,mul_add,mul_sum]
  have h := sum_range_sub (fun i : ℕ => (i:ℝ)*f i) k
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul,sub_zero] at h
  rw [← h,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

variable (F : ℕ → ℕ → ℂ)
def loss (k i : ℕ) : ℝ := Complex.normSq (F k i) / height k

def rise (k i : ℕ) : ℝ :=
  Complex.normSq (F (k+1) i - F k i) + Complex.normSq (F (k+1) (i+1) - F k i)

def outlay (k : ℕ) := ∑ i ∈ range k, rise F k i

def total (k : ℕ) := Complex.normSq (F 1 0) + ∑ i ∈ range k, outlay F i

theorem outlay_nn (k : ℕ) : 0 ≤ outlay F k :=
  sum_nonneg fun _ _ => add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem total_nn (k : ℕ) : 0 ≤ total F k :=
  add_nonneg (Complex.normSq_nonneg _) (sum_nonneg fun _ _ => outlay_nn F _)

theorem total_mono : Monotone (total F) := by
  refine monotone_nat_of_le_succ ?_
  intro k
  rw [total,total,sum_range_succ,← add_assoc]
  exact le_add_of_nonneg_right (outlay_nn F k)

theorem piece {k : ℕ} (h : 0 < k) (i j : ℕ) :
    loss F (k+1) j ≤ loss F k i + k * Complex.normSq (F (k+1) j - F k i) := by
  have d := stair_cauchy (F k i) (F (k+1) j - F k i) (height_pos h)
    (by exact_mod_cast h : 0 < (k:ℝ))
  rwa [add_sub_cancel,← step h] at d

theorem forward {k i : ℕ} (h : 0 < k) (u : i < k) :
    ((k:ℝ)-i)*loss F (k+1) i + ((i:ℝ)+1)*loss F (k+1) (i+1) ≤
      ((k:ℝ)+1)*loss F k i + k*((k:ℝ)+1)*rise F k i := by
  have l : (i:ℝ) < k := by exact_mod_cast u
  have a := mul_le_mul_of_nonneg_left (piece F h i i) (sub_nonneg.mpr l.le)
  have b := mul_le_mul_of_nonneg_left (piece F h i (i+1)) (by positivity : 0 ≤ (i:ℝ)+1)
  rw [rise]
  have x := mul_nonneg (show 0 ≤ (k:ℝ)*(i+1) by positivity)
    (Complex.normSq_nonneg (F (k+1) i - F k i))
  have y := mul_nonneg (mul_nonneg (show 0 ≤ (k:ℝ) by positivity) (sub_nonneg.mpr l.le))
    (Complex.normSq_nonneg (F (k+1) (i+1) - F k i))
  linarith

theorem uniform {k : ℕ} (h : 0 < k) :
    ∑ i ∈ range k, loss F k i ≤ (k:ℝ)*total F k := by
  induction k, h using Nat.le_induction with
  | base => simp [loss,total,height_one,outlay]
  | succ k h ih =>
    have a := sum_le_sum (s:=range k) fun i p => forward F h (mem_range.mp p)
    conv at a => rhs; rw [sum_add_distrib,← mul_sum,← mul_sum]
    have y : total F (k+1) = total F k + outlay F k := by rw [total,total,sum_range_succ,add_assoc]
    rw [Nat.cast_succ,y]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by exact_mod_cast h)
    rw [split_weight]
    refine a.trans ?_
    have b := mul_le_mul_of_nonneg_left ih (show 0 ≤ (k:ℝ)+1 by positivity)
    unfold outlay
    linarith

theorem row {m k : ℕ} (a : k ≤ m) :
    ∑ i ∈ range k, Complex.normSq (F k i) ≤ (k:ℝ) * (height m * total F m) := by
  by_cases h : k = 0
  · simp [h]
  have p : 0 < k := by omega
  have z := uniform F p
  rw [show (∑ i ∈ range k, loss F k i) =
      (∑ i ∈ range k, Complex.normSq (F k i)) / height k from (sum_div ..).symm,
    div_le_iff₀ (height_pos p)] at z
  refine z.trans ?_
  rw [mul_assoc,mul_comm (total ..)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (height_mono a) (total_mono F a) (total_nn F k)
      (zero_le_one.trans (one_le (p.trans_le a)))) (by positivity)

theorem triangle {n : ℕ} (p : 2 < n) :
    (∑ k ∈ range n, ∑ i ∈ range k, Complex.normSq (F k i)) ≤
      scale n * total F (n-1) := by
  have a := sum_le_sum (s:=range n) fun k h => row F
    (show k ≤ n-1 from Nat.le_sub_one_of_lt (mem_range.mp h))
  rw [← sum_mul,← Nat.cast_sum,sum_range_id,← Nat.choose_two_right] at a
  rw [scale,mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (height_pos (by omega : 0 < n-1)).le (total_nn F _)))

end ClockNetwork.Layer
