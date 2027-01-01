import SliceAccuracyRestrictBase

/-! # Dimension-independent stability under restriction to a block of effects

The operator family is fixed across the three scalar coefficient lists.
The proof uses only contraction bounds, the partition of unity and both
orders of cross-block product control.
-/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open scoped Classical

variable [Fintype ι] {P : ι → Op E} {δ : ℝ} {S T : Finset ι}

private def mass (u : ι → ℝ) : ℝ := ∑ i, |u i|

private theorem mass_nonneg (u : ι → ℝ) : 0 ≤ mass u :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem part_le (S : Finset ι) (u : ι → ℝ) : ∑ i ∈ S, |u i| ≤ mass u :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _

private theorem bounded (hp : ∀ i, ‖P i‖ ≤ 1) (S : Finset ι) (u : ι → ℝ) :
    ‖weighted S P u‖ ≤ mass u := by
  refine (norm_sum_le S _).trans ((Finset.sum_le_sum ?_).trans (part_le S u))
  intro i _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hp i)

private theorem cross_bound (u v : ι → ℝ) (hd : 0 ≤ δ)
    (hh : ∀ i ∈ S, ∀ j ∈ T, ‖P i * P j‖ ≤ δ) :
    ‖weighted S P u * weighted T P v‖ ≤ mass u * mass v * δ := by
  rw [weighted, weighted, Finset.sum_mul]
  refine (norm_sum_le S _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, |u i| * (mass v * δ) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      refine (norm_sum_le T _).trans ?_
      calc
        _ ≤ ∑ j ∈ T, |u i| * (|v j| * δ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [smul_mul_assoc, mul_smul_comm, norm_smul, norm_smul,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hh i hi j hj) (abs_nonneg _)) (abs_nonneg _)
        _ ≤ _ := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (part_le T v) hd) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_assoc (mass u)]
      exact mul_le_mul_of_nonneg_right (part_le S u) (mul_nonneg (mass_nonneg _) hd)

omit [Fintype ι] in
private theorem split (hTS : T ⊆ S) (P : ι → Op E) (u : ι → ℝ) :
    weighted (S \ T) P u + weighted T P u = weighted S P u :=
  Finset.sum_sdiff hTS

/-- Left multiplication by the block total approximates restriction.
The discarded part crosses from T to its complement. On the retained
part the partition of unity supplies the reverse crossing. -/
private theorem truncate (hTS : T ⊆ S) (ht : ∑ i, P i = 1) (hd : 0 ≤ δ)
    (hf : ∀ i ∈ T, ∀ j ∉ T, ‖P i * P j‖ ≤ δ)
    (hb : ∀ i ∈ T, ∀ j ∉ T, ‖P j * P i‖ ≤ δ) (u : ι → ℝ) :
    ‖weighted T P 1 * weighted S P u - weighted T P u‖ ≤
      2 * mass (1 : ι → ℝ) * mass u * δ := by
  have hrest : weighted (Finset.univ \ T) P 1 = 1 - weighted T P 1 := by
    apply eq_sub_of_add_eq
    rw [split (Finset.subset_univ T)]
    simpa only [weighted, Pi.one_apply, Complex.ofReal_one, one_smul] using ht
  calc
    _ = ‖weighted T P 1 * weighted (S \ T) P u -
        weighted (Finset.univ \ T) P 1 * weighted T P u‖ := by
      rw [← split hTS P u, hrest, mul_add, sub_mul, one_mul]
      congr 1
      abel
    _ ≤ _ := by
      refine ((norm_sub_le _ _).trans (add_le_add
        (cross_bound 1 u hd (fun i hi j hj => hf i hi j (Finset.mem_sdiff.mp hj).2))
        (cross_bound 1 u hd (fun j hj i hi => hb i hi j (Finset.mem_sdiff.mp hj).2)))).trans_eq ?_
      ring

private theorem discrepancy (hTS : T ⊆ S) (hp : ∀ i, ‖P i‖ ≤ 1)
    (ht : ∑ i, P i = 1) (hd : 0 ≤ δ)
    (hf : ∀ i ∈ T, ∀ j ∉ T, ‖P i * P j‖ ≤ δ)
    (hb : ∀ i ∈ T, ∀ j ∉ T, ‖P j * P i‖ ≤ δ) (u v w : ι → ℝ) :
    ‖weighted T P 1 * err S P u v w - err T P u v w‖ ≤
      ((2 * mass (1 : ι → ℝ) + 1) * mass u * mass v + 2 * mass (1 : ι → ℝ) * mass w) * δ := by
  calc
    _ = ‖(weighted T P 1 * weighted S P u - weighted T P u) * weighted S P v +
        weighted T P u * weighted (S \ T) P v -
        (weighted T P 1 * weighted S P w - weighted T P w)‖ := by
      rw [err, err, ← split hTS P v, mul_sub, sub_mul, mul_assoc,
        mul_add (weighted T P u)]
      congr 1
      abel
    _ ≤ _ := by
      have h₁ := (norm_mul_le _ _).trans
        (mul_le_mul (truncate hTS ht hd hf hb u) (bounded hp S v)
          (norm_nonneg _) ((norm_nonneg _).trans (truncate hTS ht hd hf hb u)))
      have h₂ : ‖weighted T P u * weighted (S \ T) P v‖ ≤ mass u * mass v * δ :=
        cross_bound u v hd (fun i hi j hj => hf i hi j (Finset.mem_sdiff.mp hj).2)
      refine ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (truncate hTS ht hd hf hb w))).trans_eq ?_
      ring

/-- The coefficient uses only the label count and scalar ℓ¹ norms.
In particular it is independent of the fiber, index subset and effects. -/
theorem restrict_estimate (u v w : ι → ℝ) (hTS : T ⊆ S) (hp : ∀ i, ‖P i‖ ≤ 1)
    (ht : ∑ i, P i = 1) (hd : 0 ≤ δ)
    (hf : ∀ i ∈ T, ∀ j ∉ T, ‖P i * P j‖ ≤ δ)
    (hb : ∀ i ∈ T, ∀ j ∉ T, ‖P j * P i‖ ≤ δ) :
    let N := (Fintype.card ι : ℝ)
    ‖err T P u v w‖ ≤ N * ‖err S P u v w‖ +
      ((2*N+1) * (∑ i, |u i|) * (∑ i, |v i|) + 2*N * (∑ i, |w i|)) * δ := by
  have h := discrepancy hTS hp ht hd hf hb u v w
  have he : mass (1 : ι → ℝ) = (Fintype.card ι : ℝ) := by simp [mass]
  have hq := bounded hp T 1
  rw [he] at h hq
  have hbnd := (norm_mul_le (weighted T P 1) (err S P u v w)).trans
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  exact (show err T P u v w = weighted T P 1 * err S P u v w -
    (weighted T P 1 * err S P u v w - err T P u v w) from (sub_sub_cancel _ _).symm) ▸
      ((norm_sub_le _ _).trans (add_le_add hbnd h))

/-- The same constant works for all complex inner product spaces,
including the zero space, and all choices of the normalized weights. -/
theorem restrict_bound (S T : Finset ι) (u v w : ι → ℝ) (hTS : T ⊆ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (P : ι → Pair.Op E), (∀ i, ‖P i‖ ≤ 1) → (∑ i, P i = 1) →
        ∀ δ : ℝ, 0 ≤ δ →
          (∀ i ∈ T, ∀ j ∉ T, ‖P i * P j‖ ≤ δ) →
          (∀ i ∈ T, ∀ j ∉ T, ‖P j * P i‖ ≤ δ) →
          ‖err T P u v w‖ ≤ C * (‖err S P u v w‖ + δ) := by
  let N := (Fintype.card ι : ℝ)
  let D := (2*N+1) * mass u * mass v + 2*N * mass w
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hD : 0 ≤ D := add_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (mass_nonneg _)) (mass_nonneg _))
    (mul_nonneg (by positivity) (mass_nonneg _))
  refine ⟨1 + N + D, by positivity, ?_⟩
  intro E _ _ P hp ht δ hd hf hb
  apply (restrict_estimate u v w hTS hp ht hd hf hb).trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (show N ≤ 1+N+D by linarith) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (show D ≤ 1+N+D by linarith) hd)

#print axioms restrict_estimate
#print axioms restrict_bound
end ADM.Slice.Accuracy
