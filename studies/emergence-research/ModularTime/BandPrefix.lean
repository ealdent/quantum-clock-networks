import ModularTime.BinomialRatio

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {m n i k : ℕ} {q : ℕ → ℕ → ℝ}


def rowsum (n : ℕ) (q : ℕ → ℕ → ℝ) (i : ℕ) := ∑ j ∈ range (n+1), q i j

theorem Band.restrict (h : Band m n q) (hi : i ≤ k) :
    ∑ j ∈ Icc (m-k) n, q i j = rowsum n q i := by
  refine sum_subset (fun j hj => mem_range.mpr ?_) ?_
  · exact Nat.lt_succ_of_le (mem_Icc.mp hj).2
  intro j hj hj'
  simp only [mem_Icc,mem_range] at hj hj'
  exact h.zero _ _ (by omega)

theorem Band.total_eq (h : Band m n q) :
    total n q = ∑ i ∈ Icc (m-n) n, rowsum n q i := by
  symm
  refine sum_subset (fun j hj => mem_range.mpr ?_) ?_
  · exact Nat.lt_succ_of_le (mem_Icc.mp hj).2
  intro j hj hj'
  simp only [mem_Icc,mem_range] at hj hj'
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  exact h.zero _ _ (by omega)

theorem reflect_sum (nm : n ≤ m) (kn : k ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ Icc (m-k) n, f j = ∑ i ∈ Icc (m-n) k, f (m-i) := by
  apply sum_nbij' (m-·) (m-·)
  all_goals simp only [mem_Icc]
  all_goals intro a ha
  all_goals first | omega | rw [show m-(m-a) = a by omega]

/-- Each initial group of rows can see at most a terminal group of columns.
The test vector uses the actual row sums, scaled by the squared column norms. -/
theorem Band.partial_sums (h : Band m n q) (nm : n ≤ m) (kn : k ≤ n) :
    ∑ i ∈ Icc (m-n) k, (rowsum n q i)^2 / mass n i ≤
      ∑ i ∈ Icc (m-n) k, mass n (m-i) := by
  let a (i : ℕ) := rowsum n q i / mass n i
  let s := Icc (m-n) k
  have left :
      (∑ i ∈ s, ∑ j ∈ Icc (m-k) n, a i * (1:ℝ) * q i j) =
        ∑ i ∈ s, (rowsum n q i)^2 / mass n i := by
    apply sum_congr rfl
    intro i hi
    rw [← Finset.mul_sum,h.restrict (mem_Icc.mp hi).2,mul_one]
    unfold a
    ring
  have right : cost n s a = ∑ i ∈ s, (rowsum n q i)^2 / mass n i := by
    apply sum_congr rfl
    intro i hi
    have hi' := mass_pos ((mem_Icc.mp hi).2.trans kn)
    unfold a
    field_simp
  have u := h.contract s (Icc (m-k) n) a (fun _ => 1)
  rw [left,right] at u
  simp only [cost,one_pow,one_mul,reflect_sum nm kn] at u
  unfold s at u
  linarith


end ModularTime.Horizon

