import SliceLaunchJensenCore

/-! # Combining all outcomes with the same numerical reading -/
noncomputable section
namespace ADM.Slice.LaunchJensen
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r : ι → ℝ}

def block (P : ι → Op E) (r : ι → ℝ) (s : ℝ) : Op E :=
  ∑ i ∈ Finset.univ.filter (fun i => r i = s), P i

variable [CompleteSpace E]

theorem block_outcome (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i)
    (h : average P r * reciprocal P r = 1) (s : ℝ) (j : ι) :
    block P r s * P j = if s = r j then P j else 0 := by
  rw [block,Finset.sum_mul]
  split
  next he =>
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) ?_) ?_
    · intro i hi hn
      apply orthogonal ha hp ht hr h
      intro hx
      exact hn (Finset.mem_filter.mpr ⟨hi,hx.trans he.symm⟩)
    · rw [← Finset.sum_mul,ht,one_mul]
  next he =>
    refine Finset.sum_eq_zero fun i hi => orthogonal ha hp ht hr h ?_
    exact fun h => he ((Finset.mem_filter.mp hi).2.symm.trans h)

theorem block_mul (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i)
    (h : average P r * reciprocal P r = 1) (s t : ℝ) :
    block P r s * block P r t = if s = t then block P r s else 0 := by
  rw [show block P r t = ∑ i ∈ Finset.univ.filter (fun i => r i = t), P i from rfl,
    Finset.mul_sum]
  split
  next he =>
    subst t
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [block_outcome ha hp ht hr h,if_pos (Finset.mem_filter.mp hi).2.symm]
  next he =>
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [block_outcome ha hp ht hr h,if_neg (fun e => he (e.trans (Finset.mem_filter.mp hi).2))]

private theorem kills (D : Resolve.Detector ι E) {S : Finset ι} {j : ι}
    (hj : j ∈ S) {A : Op E} (h : D.event S * A = 0) : D.effect j * A = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  have h₁ := D.event_sq_le {j} (A x)
  have h₂ := D.event_mono (Finset.singleton_subset_iff.mpr hj) (A x)
  have hz : D.event S (A x) = 0 := by
    rw [← ContinuousLinearMap.mul_apply,h,ContinuousLinearMap.zero_apply]
  rw [hz,inner_zero_right,Complex.zero_re] at h₂
  have hb := h₁.trans h₂
  rw [Resolve.Detector.event,Finset.sum_singleton] at hb
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply]
  by_contra hz
  exact (not_lt_of_ge hb) (pow_pos (norm_pos_iff.mpr hz) 2)

/-- It suffices to test idempotence at each reported value. No product test
between distinct blocks and no regularity within a block is needed. -/
theorem grouped_iff (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i) :
    average P r * reciprocal P r = 1 ↔ ∀ s, block P r s * block P r s = block P r s := by
  constructor
  · intro h s
    exact (block_mul ha hp ht hr h s s).trans (if_pos rfl)
  intro h
  classical
  refine of_orthogonal ht hr fun i j he => ?_
  let D : Resolve.Detector ι E := ⟨r,P,ht,hp,ha⟩
  let S := Finset.univ.filter (fun i => r i = r j)
  have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hi : i ∈ Sᶜ := Finset.mem_compl.mpr (fun h => he (Finset.mem_filter.mp h).2)
  have hid : D.event S * D.event S = D.event S := h (r j)
  have hc : D.event Sᶜ = 1 - D.event S := by
    rw [eq_sub_iff_add_eq,add_comm,Resolve.Detector.event,Resolve.Detector.event,
      Finset.sum_add_sum_compl,D.total]
  have hx : P i * D.event S = 0 :=
    kills D hi (by rw [hc,sub_mul,one_mul,hid,sub_self])
  have hy : P j * (1-D.event S) = 0 :=
    kills D hj (by rw [mul_sub,mul_one,hid,sub_self])
  rw [mul_sub,mul_one,sub_eq_zero] at hy
  have hz := congrArg star hy
  rw [(ha j).star_eq,star_mul,(D.event_self S).star_eq,(ha j).star_eq] at hz
  rw [hz,← mul_assoc,hx,zero_mul]

#print axioms block_outcome
#print axioms block_mul
#print axioms grouped_iff
end ADM.Slice.LaunchJensen
