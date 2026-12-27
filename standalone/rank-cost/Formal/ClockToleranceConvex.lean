import Formal.ClockToleranceNecessary

/-!
Average over the d² possible reports. By the square
inequality, the two averaged differences remain inside
the same disk as the individual differences.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

def avg (f : Choice d → ℝ) := (∑ i, f i) / (d:ℝ)^2

variable (f g : Choice d → ℝ)
theorem avg_add : avg (fun p => f p+g p) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

theorem avg_sub : avg (fun p => f p-g p) = avg f - avg g := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

theorem avg_mul (b : ℝ) : avg (fun p => b*f p) = b*avg f := by
  rw [avg,avg,← mul_sum,mul_div_assoc]

theorem avg_nn (h : ∀ p, 0 ≤ f p) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun _ _ => h _) (sq_nonneg _)

theorem avg_const (d : ℕ) [NeZero d] (c : ℝ) : avg (d:=d) (fun _ => c) = c := by
  have a : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [avg,sum_const,nsmul_eq_mul,card_univ,all_real,mul_div_cancel_left₀ _ (by positivity)]

theorem avg_le (c : ℝ) (h : ∀ p, f p ≤ c) : avg f ≤ c := by
  have e := avg_nn (fun p => c-f p) (fun p => sub_nonneg.mpr (h p))
  rw [avg_sub,avg_const] at e
  exact sub_nonneg.mp e

theorem convex : avg f ^ 2 ≤ avg (fun p => f p ^ 2) := by
  have e := avg_square univ f
  rw [card_univ,all_real] at e
  have a : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  unfold avg
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right e (sq_nonneg _)).trans_eq (by ring)

theorem disk_avg (q : ℝ) (h : ∀ p, disk (f p) (g p) ≤ q) :
    disk (avg f) (avg g) ≤ q := by
  unfold disk
  apply (add_le_add (convex f) (convex g)).trans
  rw [← avg_add]
  exact avg_le _ q h

end ClockNetwork.Tolerance
