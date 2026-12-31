import SliceAccuracyVarianceDeviation

/-! # Dimension-independent stability of separation by real readings -/
noncomputable section
namespace ADM.Slice.Accuracy
open Pair Cone
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1350000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {P : ι → Op E} {i j : ι}
open LaunchJensen (deviation)

/-- Quantitative orthogonality, retaining the two effect norms. -/
theorem weighted_overlap (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (r : ι → ℝ) (i j : ι) :
    |r i - r j| * ‖P i * P j‖ ≤
      (‖P i‖ + ‖P j‖) * (Real.sqrt ‖dispersion P r‖ / 2) := by
  have hd : deviation P r j - deviation P r i = ((r i-r j:ℝ):ℂ) • (1:Op E) := by
    rw [deviation,deviation,Complex.ofReal_sub,sub_smul]
    abel
  have he : P i * (deviation P r j * P j) - (P i * deviation P r i) * P j =
      ((r i-r j:ℝ):ℂ) • (P i * P j) := by
    rw [← mul_assoc,← sub_mul,← mul_sub,hd,mul_smul_comm,mul_one,smul_mul_assoc]
  calc
    _ = ‖P i * (deviation P r j * P j) - (P i * deviation P r i) * P j‖ := by
      rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖P i * (deviation P r j * P j)‖ + ‖(P i * deviation P r i) * P j‖ :=
      norm_sub_le _ _
    _ ≤ ‖P i‖ * ‖deviation P r j * P j‖ + ‖P i * deviation P r i‖ * ‖P j‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ ‖P i‖ * (Real.sqrt ‖dispersion P r‖ / 2) +
        (Real.sqrt ‖dispersion P r‖ / 2) * ‖P j‖ :=
      add_le_add
        (mul_le_mul_of_nonneg_left (deviation_norm_left ha hp ht r j) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (deviation_norm ha hp ht r i) (norm_nonneg _))
    _ = _ := by ring

theorem variance_tight (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (r : ι → ℝ) (i j : ι) :
    |r i - r j| * ‖P i * P j‖ ≤ Real.sqrt
      ‖weighted Finset.univ P r * weighted Finset.univ P r -
        weighted Finset.univ P (fun k => (r k)^2)‖ := by
  refine (weighted_overlap ha hp ht r i j).trans ?_
  refine (mul_le_mul_of_nonneg_right (add_le_add (effect_norm ha hp ht i)
    (effect_norm ha hp ht j)) (by positivity : 0 ≤ Real.sqrt ‖dispersion P r‖ / 2)).trans_eq ?_
  rw [dispersion,norm_sub_rev]
  ring

theorem variance_bound (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (r : ι → ℝ) (i j : ι) :
    |r i - r j| * ‖P i * P j‖ ≤ 2 * Real.sqrt
      ‖weighted Finset.univ P r * weighted Finset.univ P r -
        weighted Finset.univ P (fun k => (r k)^2)‖ :=
  (variance_tight ha hp ht r i j).trans
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))

/-- This estimate also handles a pair with only one index in the subset,
using zero as the omitted outcome's reading. -/
theorem masked_bound (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (S : Finset ι) (r : ι → ℝ) (i j : ι) :
    |masked S r i - masked S r j| * ‖P i * P j‖ ≤
      Real.sqrt ‖weighted S P r * weighted S P r - weighted S P (fun k => (r k)^2)‖ := by
  have he : (fun i => masked S r i ^ 2) = masked S (fun i => r i ^ 2) := by
    funext i
    by_cases hi : i ∈ S
    · rw [masked_mem _ hi,masked_mem _ hi]
    · rw [masked_notMem _ hi,masked_notMem _ hi,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have h := variance_tight ha hp ht (masked S r) i j
  rwa [weighted_masked,he,weighted_masked] at h

theorem subset_tight (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (S : Finset ι) (r : ι → ℝ) (hi : i ∈ S) (hj : j ∈ S) :
    |r i - r j| * ‖P i * P j‖ ≤
      Real.sqrt ‖weighted S P r * weighted S P r - weighted S P (fun k => (r k)^2)‖ := by
  have h := masked_bound ha hp ht S r i j
  rwa [masked_mem _ hi,masked_mem _ hj] at h

theorem subset_bound (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (S : Finset ι) (r : ι → ℝ) (hi : i ∈ S) (hj : j ∈ S) :
    |r i - r j| * ‖P i * P j‖ ≤
      2 * Real.sqrt ‖weighted S P r * weighted S P r - weighted S P (fun k => (r k)^2)‖ :=
  (subset_tight ha hp ht S r hi hj).trans
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))

#print axioms weighted_overlap
#print axioms variance_tight
#print axioms variance_bound
#print axioms masked_bound
#print axioms subset_tight
#print axioms subset_bound
end ADM.Slice.Accuracy
