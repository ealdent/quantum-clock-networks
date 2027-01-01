import SliceLaunchJensen

/-! # Weighted finite sums of noncommuting effects -/
noncomputable section
namespace ADM.Slice.Cone
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r u v : ι → ℝ} {S T : Finset ι} {i j : ι}

def weighted (S : Finset ι) (P : ι → Pair.Op E) (w : ι → ℝ) : Pair.Op E :=
  ∑ i ∈ S, (w i : ℂ) • P i

theorem weighted_form (S : Finset ι) (P : ι → Op E) (w : ι → ℝ) (x : E) :
    (⟪x,weighted S P w x⟫_ℂ).re = ∑ i ∈ S, w i * (⟪x,P i x⟫_ℂ).re := by
  rw [weighted,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]

variable [CompleteSpace E]

theorem weighted_self (ha : ∀ i, IsSelfAdjoint (P i)) (S : Finset ι) (w : ι → ℝ) :
    IsSelfAdjoint (weighted S P w) := by
  rw [IsSelfAdjoint,weighted,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,(ha i).star_eq]

#print axioms weighted_form
#print axioms weighted_self
end ADM.Slice.Cone
