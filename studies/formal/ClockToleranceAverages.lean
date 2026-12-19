import Formal.ClockToleranceGrid

/-!
Statistics around a target pair before averaging
over all guesses. A row need not be a normalized
distribution over the true inputs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (d2 : 2 ≤ d) (p : Choice d) (f : Choice d → ℝ)
def nearAvg := sides p f / (2*n d)
def farAvg := remote p f / (n d)^2
def spend := disk (f p-nearAvg p f) (nearAvg p f-farAvg p f)

theorem nn_sides (g : ∀ x, 0 ≤ f x) : 0 ≤ sides p f :=
  add_nonneg (sum_nonneg fun _ _ => g _) (sum_nonneg fun _ _ => g _)

theorem nn_remote (g : ∀ x, 0 ≤ f x) : 0 ≤ remote p f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => g _

include d2
theorem total_sides : 2*n d*nearAvg p f = sides p f :=
  mul_div_cancel₀ _ (by have := positive_n d2;positivity)

theorem total_remote : (n d)^2*farAvg p f = remote p f :=
  mul_div_cancel₀ _ (by have := positive_n d2;positivity)

theorem total_row :
    f p + 2*n d*nearAvg p f + (n d)^2*farAvg p f = ∑ q, f q := by
  rw [total_sides d2,total_remote d2,grid p]

theorem near_pos (g : ∀ x, 0 ≤ f x) : 0 ≤ nearAvg p f :=
  div_nonneg (nn_sides p f g) (mul_nonneg (by norm_num) (positive_n d2).le)

omit d2 in
theorem far_pos (g : ∀ x, 0 ≤ f x) : 0 ≤ farAvg p f :=
  div_nonneg (nn_remote p f g) (sq_nonneg _)

omit d2 in
theorem avg_square {K : Type} (s : Finset K) (v : K → ℝ) :
    (∑ i ∈ s, v i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, (v i)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) v

end ClockNetwork.Tolerance
