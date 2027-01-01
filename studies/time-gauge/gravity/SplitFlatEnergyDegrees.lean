import SplitFlatEnergyCentered

/-! # Orthogonal summation over homogeneous fluctuation degrees -/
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

variable {r : ℕ}

theorem block_sums_orthogonal {k m : ℕ} {P Q : Cell n → Chart n Slot}
    (hk : k ≠ m) (hp : ∀ x, (P x).On (fun l => l.length = k))
    (hq : ∀ y, (Q y).On (fun l => l.length = m)) :
    ⟪Finite.embed (∑ x, (P x).wick (Fock n) 1),
      Finite.embed (∑ y, (Q y).wick (Fock n) 1)⟫_ℂ = 0 := by
  rw [map_sum, map_sum, sum_inner]
  refine sum_eq_zero fun x _ => ?_
  rw [inner_sum]
  refine sum_eq_zero fun y _ => ?_
  rw [Finite.realizes.inner, block_gram_degree hk (hp x) (hq y)]

theorem block_sum_pythagoras (S : Finset ℕ) (a : ℕ → ℂ) (P : ℕ → Cell n → Chart n Slot)
    (hl : ∀ k ∈ S, ∀ x, (P k x).On (fun l => l.length = k)) :
    ‖Finite.embed (∑ k ∈ S, a k • ∑ x, (P k x).wick (Fock n) 1)‖^2 =
      ∑ k ∈ S, ‖a k‖^2 * ‖Finite.embed (∑ x, (P k x).wick (Fock n) 1)‖^2 := by
  rw [map_sum, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [inner_sum, sum_eq_single_of_mem k hk]
  · rw [inner_self_eq_norm_sq, map_smul, norm_smul, mul_pow]
  intro m hm he
  rw [map_smul, map_smul, inner_smul_left, inner_smul_right,
    block_sums_orthogonal he.symm (hl k hk) (hl m hm), mul_zero, mul_zero]

theorem block_sum_degrees (S : Finset ℕ) (a : ℕ → ℂ) (P : ℕ → Cell n → Chart n Slot)
    (b : ℕ → ℝ) (hk : ∀ k ∈ S, 0 < k)
    (hm : ∀ k ∈ S, ∀ x, Cost.mass (P k x) ≤ b k)
    (hl : ∀ k ∈ S, ∀ x, (P k x).On (fun l => l.length = k))
    (hs : ∀ k ∈ S, ∀ x, (P k x).On (fun l => ∀ v ∈ l, Cost.Within r x v.1)) :
    ‖Finite.embed (∑ k ∈ S, a k • ∑ x, (P k x).wick (Fock n) 1)‖^2 ≤
      ∑ k ∈ S, ‖a k‖^2 * (energyConst r k * Real.sqrt (count n) *
        (Real.sqrt (count n))^k * b k)^2 := by
  rw [block_sum_pythagoras S a P hl]
  refine sum_le_sum fun k hv => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (block_sum_norm (hk k hv) _ (hm k hv) (hl k hv) (hs k hv)) 2

#print axioms block_sums_orthogonal
#print axioms block_sum_pythagoras
#print axioms block_sum_degrees

end ADM.Split.FlatPair
