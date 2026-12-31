import SliceConePositive

/-! # Restricting weighted identities to an isolated subset of outcomes -/
noncomputable section
namespace ADM.Slice.Cone
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {u v w : ι → ℝ} {S T : Finset ι} {i j : ι}
variable [CompleteSpace E]

theorem flip_pair (ha : ∀ i, IsSelfAdjoint (P i)) (h : P i * P j = 0) :
    P j * P i = 0 := by
  have he := congrArg star h
  rwa [star_mul,(ha i).star_eq,(ha j).star_eq,star_zero] at he

variable [Fintype ι]

/-- Left multiplication by the block keeps the selected outcomes. -/
theorem restrict_left (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hTS : T ⊆ S) (ho : ∀ i ∈ T, ∀ j ∉ T, P i * P j = 0) (u : ι → ℝ) :
    (∑ i ∈ T, P i) * weighted S P u = weighted T P u := by
  have hon (j : ι) (hj : j ∈ T) : (∑ i ∈ T, P i) * P j = P j := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ T)
      fun i _ hi => flip_pair ha (ho j hj i hi)) ?_
    rw [← Finset.sum_mul,ht,one_mul]
  have hoff (j : ι) (hj : j ∉ T) : (∑ i ∈ T, P i) * P j = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun i hi => ho i hi j hj
  rw [weighted,weighted,Finset.mul_sum,← Finset.sum_subset hTS ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_smul_comm,hon j hj]
  · intro j _ hj
    rw [mul_smul_comm,hoff j hj,smul_zero]

theorem restrict_right (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hTS : T ⊆ S) (ho : ∀ i ∈ T, ∀ j ∉ T, P i * P j = 0) (u : ι → ℝ) :
    weighted S P u * (∑ i ∈ T, P i) = weighted T P u := by
  have hs : IsSelfAdjoint (∑ i ∈ T, P i) := by
    rw [IsSelfAdjoint,star_sum]
    exact Finset.sum_congr rfl fun i _ => ha i
  have he := congrArg star (restrict_left ha ht hTS ho u)
  rwa [star_mul,(weighted_self ha S u).star_eq,hs.star_eq,(weighted_self ha T u).star_eq] at he

/-- No positivity, commutativity inside either block, or numerical separation
of the weights is required. -/
theorem restrict (ha : ∀ i, IsSelfAdjoint (P i)) (ht : ∑ i, P i = 1)
    (hTS : T ⊆ S) (ho : ∀ i ∈ T, ∀ j ∉ T, P i * P j = 0)
    (h : weighted S P u * weighted S P v = weighted S P w) :
    weighted T P u * weighted T P v = weighted T P w := by
  have he := congrArg (fun A : Op E => (∑ i ∈ T, P i) * A) h
  dsimp only at he
  rw [← mul_assoc,restrict_left ha ht hTS ho,restrict_left ha ht hTS ho] at he
  rw [← restrict_right ha ht (Finset.Subset.refl T) ho u,mul_assoc,
    restrict_left ha ht hTS ho v] at he
  exact he

#print axioms flip_pair
#print axioms restrict_left
#print axioms restrict_right
#print axioms restrict
end ADM.Slice.Cone
