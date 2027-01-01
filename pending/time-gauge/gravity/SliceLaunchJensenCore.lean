import SliceLaunchJensenBase

/-! # Equality for a positive operator measure with finitely many readings -/
noncomputable section
namespace ADM.Slice.LaunchJensen
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r : ι → ℝ}
variable [CompleteSpace E]

theorem on_right (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i)
    (h : average P r * reciprocal P r = 1) (i : ι) :
    P i * average P r = (r i : ℂ) • P i := by
  have hz : P i * deviation P r i = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply]
    have hb := term_bound ha hp ht hr i x
    rw [h,one_mul,sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,
      Complex.zero_re] at hb
    by_contra hx
    exact (not_lt_of_ge hb) (mul_pos (inv_pos.mpr (hr i))
      (pow_pos (norm_pos_iff.mpr hx) 2))
  rwa [deviation,mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at hz

theorem on_left (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i)
    (h : average P r * reciprocal P r = 1) (i : ι) :
    average P r * P i = (r i : ℂ) • P i := by
  have he := congrArg star (on_right ha hp ht hr h i)
  rwa [star_mul,(average_self ha r).star_eq,(ha i).star_eq,star_smul,
    Complex.star_def,Complex.conj_ofReal,(ha i).star_eq] at he

theorem orthogonal (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i)
    (h : average P r * reciprocal P r = 1) {i j : ι} (hne : r i ≠ r j) :
    P i * P j = 0 := by
  have he : (r i : ℂ) • (P i * P j) = (r j : ℂ) • (P i * P j) := by
    rw [← smul_mul_assoc,← on_right ha hp ht hr h i,mul_assoc,on_left ha hp ht hr h j,
      mul_smul_comm]
  by_contra hz
  exact hne (Complex.ofReal_injective (smul_left_injective ℂ hz he))

omit [CompleteSpace E] in
theorem of_orthogonal (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i)
    (ho : ∀ i j, r i ≠ r j → P i * P j = 0) :
    average P r * reciprocal P r = 1 := by
  have hall (j : ι) : average P r * P j = (r j : ℂ) • P j := by
    rw [average,Finset.sum_mul]
    calc
      _ = ∑ i, (r j : ℂ) • (P i * P j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc]
        by_cases he : r i = r j
        · rw [he]
        · rw [ho i j he,smul_zero,smul_zero]
      _ = _ := by rw [← Finset.smul_sum,← Finset.sum_mul,ht,one_mul]
  rw [reciprocal,Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl (g := P) fun i _ => ?_) ht
  rw [mul_smul_comm,hall,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (hr i).ne')]

/-- The converse permits arbitrary refinements inside a common reading. -/
theorem equality_iff (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i) :
    average P r * reciprocal P r = 1 ↔ ∀ i j, r i ≠ r j → P i * P j = 0 :=
  ⟨fun h _ _ => orthogonal ha hp ht hr h,of_orthogonal ht hr⟩

omit [CompleteSpace E] in
theorem sharp_of_orthogonal [DecidableEq ι] (ht : ∑ i, P i = 1)
    (ho : ∀ i j, i ≠ j → P i * P j = 0) (i j : ι) :
    P i * P j = if i = j then P i else 0 := by
  split
  next he =>
    subst j
    have hw : P i * ∑ k, P k = P i * P i := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        (fun k _ hk => ho i k (Ne.symm hk))
    rwa [ht,mul_one,eq_comm] at hw
  next he => exact ho _ _ he

theorem sharp [DecidableEq ι] (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i)
    (h : average P r * reciprocal P r = 1) (hi : Function.Injective r) (i j : ι) :
    P i * P j = if i = j then P i else 0 :=
  sharp_of_orthogonal ht (fun _ _ he => orthogonal ha hp ht hr h (fun hh => he (hi hh))) i j

#print axioms on_left
#print axioms orthogonal
#print axioms equality_iff
#print axioms sharp_of_orthogonal
#print axioms sharp
end ADM.Slice.LaunchJensen
