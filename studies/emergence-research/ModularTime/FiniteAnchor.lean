import ModularTime.FiniteVariation

open Set MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ModularTime.RayModel

open Finset
def weightTerm (h : ℝ) (j : ℕ) := 1/(2+j*h)
def atZero (N : ℕ) (h : ℝ) := 1 + ∑ k ∈ range N, weightTerm h k

def above (N : ℕ) (h : ℝ) (j : ℕ) :=
  weightTerm h j + h * (∑ k ∈ Ico (j+1) N, weightTerm h k) +
    ∑ k ∈ range (j+1), (1:ℝ) / ((N-j+k:ℕ):ℝ)

variable {h : ℝ} {N j : ℕ}

theorem term_ge (p : 0 < h) (m : h < 1) (k : ℕ) :
    1 / ((k:ℝ)+2) ≤ weightTerm h k := by
  unfold weightTerm
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem anchor_sum (p : 0 < h) (m : h < 1) (n : 3 ≤ N) (w : j < N) :
    (∑ k ∈ range (j+1), 1 / ((N-j+k:ℕ):ℝ)) < 1 + ∑ k ∈ range j, weightTerm h k := by
  let u := N-j
  have l : 0 < u := Nat.sub_pos_of_lt w
  have r : (1:ℝ)/u ≤ 1 :=
    one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num) (by exact_mod_cast l)
      |>.trans_eq one_div_one
  have a (k : ℕ) : 1/((u+k.succ:ℕ):ℝ) ≤ weightTerm h k :=
    (one_div_le_one_div_of_le (by positivity)
      (show (k:ℝ)+2 ≤ ((u+k.succ:ℕ):ℝ) by exact_mod_cast (show k+2 ≤ u+k.succ by omega))).trans
      (term_ge p m _)
  rw [sum_range_succ',Nat.add_zero,add_comm]
  rcases lt_or_eq_of_le (show 1 ≤ u from l) with q|q
  · have b : (1:ℝ)/u < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast q
    exact add_lt_add_of_lt_of_le b (sum_le_sum (fun k _ => a k))
  refine add_lt_add_of_le_of_lt r (sum_lt_sum (fun k _ => a k) ?_)
  have s : N-j = 1 := q.symm
  refine ⟨1,mem_range.mpr (by omega),?_⟩
  rw [s,weightTerm]
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

theorem anchor (p : 0 < h) (m : h < 1) (n : 3 ≤ N) (w : j < N) :
    above N h j < atZero N h := by
  have a : 0 ≤ ∑ k ∈ Ico (j+1) N, weightTerm h k :=
    sum_nonneg (fun _ _ => by unfold weightTerm; positivity)
  have u := mul_le_of_le_one_left a m.le
  have t := anchor_sum p m n w
  rw [above,atZero,← sum_range_add_sum_Ico _ (show j+1 ≤ N by omega),sum_range_succ (weightTerm h) j]
  linarith

end ModularTime.RayModel
end
