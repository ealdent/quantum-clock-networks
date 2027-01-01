import SliceConePositiveBase

/-! # Zero products of positive weighted sums separate all constituent effects -/
noncomputable section
namespace ADM.Slice.Cone
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r u v : ι → ℝ} {S T : Finset ι} {i j : ι}
variable [CompleteSpace E]

/-- A zero expectation of a positive operator forces the vector into its kernel.
This argument does not use a normalization or a bound on the operator norm. -/
theorem kills_of_form {A : Op E} (ha : IsSelfAdjoint A)
    (hp : ∀ x, 0 ≤ (⟪x,A x⟫_ℂ).re) {x : E} (hx : (⟪x,A x⟫_ℂ).re = 0) :
    A x = 0 := by
  by_contra hz
  have hn : 0 < ‖A x‖^2 := pow_pos (norm_pos_iff.mpr hz) 2
  let t := ((⟪A x,A (A x)⟫_ℂ).re + 1) / ‖A x‖^2
  have ht : t * ‖A x‖^2 = (⟪A x,A (A x)⟫_ℂ).re + 1 := div_mul_cancel₀ _ hn.ne'
  have hm : ⟪x,A (A x)⟫_ℂ = ⟪A x,A x⟫_ℂ := (ha.isSymmetric x (A x)).symm
  have he : (⟪A x,A x⟫_ℂ).re = ‖A x‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
  have h := hp ((t:ℂ) • x - A x)
  simp only [map_sub,map_smul,inner_sub_right,inner_sub_left,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,
    hx,hm,he,mul_zero,ht] at h
  linarith only [ht,h,hp (A x)]

theorem weighted_zero_iff (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (hu : ∀ i ∈ S, 0 < u i) (x : E) :
    weighted S P u x = 0 ↔ ∀ i ∈ S, P i x = 0 := by
  constructor
  · intro h i hi
    have hz : ∑ j ∈ S, u j * (⟪x,P j x⟫_ℂ).re = 0 := by
      rw [← weighted_form,h,inner_zero_right,Complex.zero_re]
    have h₀ : u i * (⟪x,P i x⟫_ℂ).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (hu j hj).le (hp j x))).mp hz i hi
    exact kills_of_form (ha i) (hp i) ((mul_eq_zero.mp h₀).resolve_left (hu i hi).ne')
  · intro h
    rw [weighted,ContinuousLinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ContinuousLinearMap.smul_apply,h i hi,smul_zero]

theorem weighted_left (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (hu : ∀ i ∈ S, 0 < u i) {A : Op E} (h : weighted S P u * A = 0) (hi : i ∈ S) :
    P i * A = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply]
  refine (weighted_zero_iff ha hp hu (A x)).mp ?_ i hi
  rw [← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.zero_apply]

theorem separate (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (hu : ∀ i ∈ S, 0 < u i) (hv : ∀ j ∈ T, 0 < v j)
    (he : weighted S P u * weighted T P v = 0) (hi : i ∈ S) (hj : j ∈ T) :
    P i * P j = 0 := by
  have h := congrArg star (weighted_left ha hp hu he hi)
  rw [star_mul,(weighted_self ha T v).star_eq,(ha i).star_eq,star_zero] at h
  have h' := congrArg star (weighted_left ha hp hv h hj)
  rwa [star_mul,(ha i).star_eq,(ha j).star_eq,star_zero] at h'

theorem separate_iff (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (hu : ∀ i ∈ S, 0 < u i) (hv : ∀ j ∈ T, 0 < v j) :
    weighted S P u * weighted T P v = 0 ↔ ∀ i ∈ S, ∀ j ∈ T, P i * P j = 0 := by
  refine ⟨fun h _ hi _ hj => separate ha hp hu hv h hi hj,fun h => ?_⟩
  rw [weighted,weighted,Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [smul_mul_assoc,mul_smul_comm,h i hi j hj,smul_zero,smul_zero]

#print axioms kills_of_form
#print axioms weighted_zero_iff
#print axioms separate
#print axioms separate_iff
end ADM.Slice.Cone
