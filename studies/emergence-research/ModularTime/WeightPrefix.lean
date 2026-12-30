import ModularTime.BandPrefix

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {m n i k : ℕ} {q : ℕ → ℕ → ℝ}


theorem abel (f w : ℕ → ℝ) {l : ℕ}
    (dec : ∀ i, l ≤ i → i < n → w (i+1) ≤ w i)
    (pos : ∀ j, j ≤ n → 0 ≤ ∑ i ∈ Icc l j, f i)
    (lk : l ≤ k) (kn : k ≤ n) :
    w k * ∑ i ∈ Icc l k, f i ≤ ∑ i ∈ Icc l k, w i * f i := by
  induction k, lk using Nat.le_induction with
  | base => simp
  | succ k lk ih =>
    rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),mul_add]
    exact add_le_add_right ((mul_le_mul_of_nonneg_right (dec _ lk kn)
      (pos k (by omega))).trans (ih (by omega))) _

theorem Band.weighted (h : Band m n q) (nm : n ≤ m) (L : m-n ≤ n) :
    ∑ i ∈ Icc (m-n) n, weight m n i * ((rowsum n q i)^2 / mass n i) ≤
    ∑ i ∈ Icc (m-n) n, geometric m n i := by
  have b : 0 ≤ ∑ i ∈ Icc (m-n) n, weight m n i *
      (mass n (m-i) - (rowsum n q i)^2 / mass n i) := by
    refine le_trans ?_ (abel _ (weight m n) (fun _ => falling nm) ?_ L le_rfl)
    · refine mul_nonneg (Real.sqrt_nonneg _) ?_
      rw [sum_sub_distrib]
      exact sub_nonneg.mpr (h.partial_sums nm le_rfl)
    · intro j hj
      rw [sum_sub_distrib]
      exact sub_nonneg.mpr (h.partial_sums nm hj)
  simp only [mul_sub,sum_sub_distrib] at b
  exact (sub_nonneg.mp b).trans_eq (sum_congr rfl fun _ hi =>
    product_weight (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)

theorem geometric_pos (L : m-n ≤ i) (hi : i ≤ n) : 0 < geometric m n i :=
  Real.sqrt_pos.mpr (mul_pos (mass_pos hi) (mass_pos (by omega)))

theorem weighted_eq (L : m-n ≤ i) (hi : i ≤ n) (x : ℝ) :
    weight m n i * (x^2 / mass n i) = x^2 / geometric m n i := by
  have a := mass_pos hi
  have b := mass_pos (show m-i ≤ n by omega)
  have c := Real.sqrt_pos.mpr a
  have d := Real.sqrt_pos.mpr b
  unfold weight geometric
  rw [Real.sqrt_div a.le,Real.sqrt_mul a.le]
  field_simp
  rw [Real.sq_sqrt a.le,mul_comm]


end ModularTime.Horizon

