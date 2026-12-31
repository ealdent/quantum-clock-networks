import SliceConePositiveWhole

/-! # Separation by the second moment of an arbitrary subset of outcomes -/
noncomputable section
namespace ADM.Slice.Cone
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r u v : ι → ℝ} {S T : Finset ι} {i j : ι}

open Classical in
/-- Extend the reported values by zero on outcomes outside the selected set. -/
def masked (S : Finset ι) (r : ι → ℝ) (i : ι) : ℝ :=
  if i ∈ S then r i else 0

theorem masked_mem (r : ι → ℝ) (hi : i ∈ S) : masked S r i = r i :=
  if_pos hi

theorem masked_notMem (r : ι → ℝ) (hi : i ∉ S) : masked S r i = 0 :=
  if_neg hi

variable [Fintype ι]

theorem weighted_masked (S : Finset ι) (P : ι → Op E) (r : ι → ℝ) :
    weighted Finset.univ P (masked S r) = weighted S P r := by
  rw [weighted,weighted,← Finset.sum_subset (Finset.subset_univ S) ?_]
  · exact Finset.sum_congr rfl fun i hi => by rw [masked_mem r hi]
  · intro i _ hi
    rw [masked_notMem r hi,Complex.ofReal_zero,zero_smul]

private theorem variance_converse (ht : ∑ i, P i = 1)
    (ho : ∀ i j, r i ≠ r j → P i * P j = 0) :
    weighted Finset.univ P r * weighted Finset.univ P r =
      weighted Finset.univ P (fun i => r i ^ 2) := by
  have hall (j : ι) : weighted Finset.univ P r * P j = (r j : ℂ) • P j := by
    rw [weighted,Finset.sum_mul]
    calc
      _ = ∑ i, (r j : ℂ) • (P i * P j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc]
        by_cases he : r i = r j
        · rw [he]
        · rw [ho i j he,smul_zero,smul_zero]
      _ = _ := by rw [← Finset.smul_sum,← Finset.sum_mul,ht,one_mul]
  unfold weighted
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change weighted Finset.univ P r * ((r j : ℂ) • P j) = _
  rw [mul_smul_comm,hall,smul_smul,Complex.ofReal_pow,sq]

variable [CompleteSpace E]

/-- Equality forces separation whenever the reported values differ after
extension by zero, and this condition suffices for equality. -/
theorem variance_iff (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) :
    weighted S P r * weighted S P r = weighted S P (fun i => r i ^ 2) ↔
      ∀ i j, masked S r i ≠ masked S r j → P i * P j = 0 := by
  have he : masked S (fun i => r i ^ 2) = fun i => masked S r i ^ 2 := by
    funext i
    by_cases hi : i ∈ S
    · rw [masked_mem _ hi,masked_mem _ hi]
    · rw [masked_notMem _ hi,masked_notMem _ hi,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [← weighted_masked S P r,← weighted_masked S P (fun i => r i ^ 2),he]
  exact ⟨fun h _ _ => variance_all ha hp ht h,variance_converse ht⟩

theorem variance_inside (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1)
    (hv : weighted S P r * weighted S P r = weighted S P (fun i => r i ^ 2))
    (hi : i ∈ S) (hj : j ∈ S) (hne : r i ≠ r j) : P i * P j = 0 := by
  refine (variance_iff ha hp ht).mp hv i j ?_
  rwa [masked_mem r hi,masked_mem r hj]

theorem variance_outside (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1)
    (hv : weighted S P r * weighted S P r = weighted S P (fun i => r i ^ 2))
    (hi : i ∈ S) (hj : j ∉ S) (hne : r i ≠ 0) : P i * P j = 0 := by
  refine (variance_iff ha hp ht).mp hv i j ?_
  rwa [masked_mem r hi,masked_notMem r hj]

/-- Version for an already isolated subset. `variance_inside` dispenses with
the isolation hypothesis altogether. -/
theorem variance (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (_ho : ∀ i ∈ S, ∀ j ∉ S, P i * P j = 0)
    (hv : weighted S P r * weighted S P r = weighted S P (fun i => r i ^ 2))
    (hi : i ∈ S) (hj : j ∈ S) (hne : r i ≠ r j) : P i * P j = 0 :=
  variance_inside ha hp ht hv hi hj hne

#print axioms weighted_masked
#print axioms variance_iff
#print axioms variance_inside
#print axioms variance_outside
#print axioms variance
end ADM.Slice.Cone
