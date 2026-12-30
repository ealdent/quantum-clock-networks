import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A rearrangement inequality for two decreasing lists and a doubly
substochastic coupling. No integrality or decomposition hypothesis. -/
namespace ModularTime
open Finset
variable {I : Type*} [LinearOrder I]

theorem prefix_weight (s : Finset I) (x y a : I → ℝ)
    (ha : Antitone a) (hp : ∀ i ∈ s, 0 ≤ a i)
    (h : ∀ k ∈ s, ∑ i ∈ s with i ≤ k, x i ≤ ∑ i ∈ s with i ≤ k, y i) :
    ∑ i ∈ s, a i * x i ≤ ∑ i ∈ s, a i * y i := by
  induction s using Finset.induction_on_max generalizing a with
  | h0 => simp
  | step k s hk ih =>
    have hn : k ∉ s := fun m => (hk k m).false
    have top : (insert k s).filter (· ≤ k) = insert k s :=
      filter_eq_self.mpr fun i hi => by
        rcases mem_insert.mp hi with rfl | hi
        · exact le_rfl
        · exact (hk i hi).le
    have hk' := h k (mem_insert_self k s)
    rw [top] at hk'
    have rest : ∀ j ∈ s, ∑ i ∈ s with i ≤ j, x i ≤ ∑ i ∈ s with i ≤ j, y i := by
      intro j hj
      simpa only [filter_insert, if_neg (hk j hj).not_ge] using h j (mem_insert_of_mem hj)
    have aux := ih (fun i => a i - a k) (fun _ _ hij => sub_le_sub (ha hij) le_rfl)
      (fun i hi => sub_nonneg.mpr (ha (hk i hi).le)) rest
    have base := mul_le_mul_of_nonneg_left hk' (hp k (mem_insert_self k s))
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at aux
    simp only [sum_insert hn] at base ⊢
    linarith

variable [Fintype I]

theorem pairing (a b : I → ℝ) (w : I → I → ℝ)
    (aa : Antitone a) (ab : Antitone b) (pa : ∀ i, 0 ≤ a i) (pb : ∀ i, 0 ≤ b i)
    (pos : ∀ i j, 0 ≤ w i j) (row : ∀ i, ∑ j, w i j ≤ 1) (col : ∀ j, ∑ i, w i j ≤ 1) :
    ∑ i, ∑ j, a i * b j * w i j ≤ ∑ i, a i * b i := by
  simp_rw [mul_assoc, ← mul_sum]
  refine prefix_weight univ _ _ _ aa (fun i _ => pa i) ?_
  intro k _
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hh := prefix_weight univ (fun j => ∑ i with i ≤ k, w i j)
    (fun j => if j ≤ k then (1:ℝ) else 0) b ab (fun j _ => pb j)
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at hh
  apply hh
  intro m _
  rcases le_total m k with h | h
  · rw [filter_eq_self.mpr (show ∀ i ∈ univ.filter (· ≤ m), i ≤ k from
      fun i hi => (mem_filter.mp hi).2.trans h)]
    refine sum_le_sum fun j _ => ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => pos i j).trans (col j)
  · have eq : ((univ.filter (· ≤ m)).filter (· ≤ k)) = univ.filter (· ≤ k) := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp (fun u => u.trans h)
    rw [eq, sum_comm]
    refine sum_le_sum fun i _ => ?_
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => pos i j).trans (row i)

end ModularTime
