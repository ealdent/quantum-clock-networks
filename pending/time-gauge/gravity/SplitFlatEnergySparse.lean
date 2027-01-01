import SplitFlatEnergyWord

/-! # A bounded overlap estimate for a sum of vectors on the lattice -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

variable {D : ℕ} {b : ℝ}

/-- Each row of the Gram matrix can be supported in a different finite set.
The estimate is uniform in the grid size. -/
theorem sparse_hilbert_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : Cell n → E) (S : Cell n → Finset (Cell n)) (hs : ∀ x, (S x).card ≤ D)
    (ho : ∀ x y, y ∉ S x → ⟪u x, u y⟫_ℂ = 0) (hb : ∀ x, ‖u x‖ ≤ b) :
    ‖∑ x, u x‖^2 ≤ (D : ℝ) * count n * b^2 := by
  have row (x : Cell n) : ‖∑ y, ⟪u x, u y⟫_ℂ‖ ≤ (D : ℝ) * b^2 := by
    rw [← sum_subset (subset_univ (S x)) (fun y _ hy => ho x y hy)]
    calc
      _ ≤ ∑ _y ∈ S x, b^2 := by
        refine norm_sum_le_of_le _ fun y _ => ?_
        rw [sq]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (hb x) (hb y) (norm_nonneg _) ((norm_nonneg _).trans (hb x)))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs x) (sq_nonneg _)
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp only [inner_sum]
  apply (Complex.re_le_norm _).trans
  calc
    _ ≤ ∑ _ : Cell n, (D : ℝ) * b^2 := norm_sum_le_of_le _ fun x _ => row x
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, card_site]; ring

theorem sparse_sum_sq (u : Cell n → Repeat.State) (S : Cell n → Finset (Cell n))
    (hs : ∀ x, (S x).card ≤ D) (ho : ∀ x y, y ∉ S x → Grid.gram (u x) (u y) = 0)
    (hb : ∀ x, ‖Finite.embed (u x)‖ ≤ b) :
    ‖Finite.embed (∑ x, u x)‖^2 ≤ (D : ℝ) * count n * b^2 := by
  rw [map_sum]
  exact sparse_hilbert_sq _ S hs
    (fun x y hy => (Finite.realizes.inner _ _).trans (ho x y hy)) hb

theorem sparse_sum_norm (u : Cell n → Repeat.State) (S : Cell n → Finset (Cell n))
    (hs : ∀ x, (S x).card ≤ D) (ho : ∀ x y, y ∉ S x → Grid.gram (u x) (u y) = 0)
    (hb : ∀ x, ‖Finite.embed (u x)‖ ≤ b) :
    ‖Finite.embed (∑ x, u x)‖ ≤ Real.sqrt D * Real.sqrt (count n) * b := by
  have h₀ := (norm_nonneg _).trans (hb 0)
  have hc := count_pos n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D), Real.sq_sqrt hc.le]
  exact sparse_sum_sq u S hs ho hb

#print axioms sparse_hilbert_sq
#print axioms sparse_sum_sq
#print axioms sparse_sum_norm

end ADM.Split.FlatPair
