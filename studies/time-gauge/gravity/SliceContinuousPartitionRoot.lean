import SliceContinuousPartitionNorm

/-! # A square root from nonnegative quadratic form values -/
noncomputable section
namespace ADM.Slice.Partition
open Filter Set
open scoped Topology ContinuousFunctionalCalculus
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {A : E →L[ℂ] E} {K : E →L[ℂ] H} {a b d t q C ε : ℝ} {f : ℝ → ℝ}

local instance : CStarAlgebra (E →L[ℂ] E) where

open scoped InnerProductSpace

/-- Express the positive operator as a square, using the quadratic form
hypothesis directly. No choice of order on operators is required. -/
theorem square_root (ha : IsSelfAdjoint A) (hp : ∀ x, 0 ≤ (⟪x,A x⟫_ℂ).re) :
    ∃ B : E →L[ℂ] E, IsSelfAdjoint B ∧ B * B = A ∧
      (∀ x, ‖B x‖^2 = (⟪x,A x⟫_ℂ).re) ∧ ‖A‖ ≤ ‖B‖^2 := by
  let B := cfc Real.sqrt A
  let D := cfc (fun s : ℝ => Real.sqrt (-s)) A
  have hb : IsSelfAdjoint B := IsSelfAdjoint.cfc
  have hd : IsSelfAdjoint D := IsSelfAdjoint.cfc
  have hzero : B * D = 0 := by
    unfold B D
    rw [← cfc_mul _ _ A (by fun_prop) (by fun_prop),← cfc_const_zero ℝ A]
    apply cfc_congr
    intro t _
    change Real.sqrt t * Real.sqrt (-t) = 0
    rcases le_total t 0 with ht | ht
    · rw [Real.sqrt_eq_zero_of_nonpos ht,zero_mul]
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht),mul_zero]
  have hA : B*B - D*D = A := by
    unfold B D
    rw [← cfc_mul _ _ A (by fun_prop) (by fun_prop),
      ← cfc_mul _ _ A (by fun_prop) (by fun_prop),
      ← cfc_sub _ _ A (by fun_prop) (by fun_prop)]
    refine Eq.trans ?_ (cfc_id' ℝ A ha)
    apply cfc_congr
    intro t _
    change Real.sqrt t * Real.sqrt t - Real.sqrt (-t) * Real.sqrt (-t) = t
    rcases le_total t 0 with ht | ht
    · rw [Real.sqrt_eq_zero_of_nonpos ht,zero_mul,Real.mul_self_sqrt (neg_nonneg.mpr ht)]
      simp
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr ht),zero_mul,Real.mul_self_sqrt ht,sub_zero]
  have hdd : D * D = 0 := by
    have he : A * D = -(D*D*D) := by
      rw [← hA,sub_mul,mul_assoc B,hzero,mul_zero,zero_sub]
    apply ContinuousLinearMap.ext
    intro x
    have hi : ⟪D (D x),D (D x)⟫_ℂ = ⟪D x,(D*D*D) x⟫_ℂ := hd.isSymmetric _ _
    have hj : (⟪D (D x),D (D x)⟫_ℂ).re = ‖D (D x)‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) _
    have hn := hp (D x)
    rw [← ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.neg_apply,
      inner_neg_right,Complex.neg_re,← hi,hj,neg_nonneg] at hn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  rw [hdd,sub_zero] at hA
  refine ⟨B,hb,hA,?_,?_⟩
  · intro x
    have he : ⟪B x,B x⟫_ℂ = ⟪x,(B*B) x⟫_ℂ := hb.isSymmetric _ _
    rw [← hA,← he]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm
  · rw [← hA,pow_two]
    exact norm_mul_le _ _

#print axioms square_root
end ADM.Slice.Partition
