import SliceConePositiveSeparate

/-! # Equality in the finite second moment inequality -/
noncomputable section
namespace ADM.Slice.Cone
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r u v : ι → ℝ} {S T : Finset ι} {i j : ι}

private theorem spread (A R : Op E) (b : ℝ) :
    (A - (b:ℂ) • (1 : Op E)) * R * (A - (b:ℂ) • (1 : Op E)) =
      A * R * A - A * ((b:ℂ) • R) - (((b:ℂ) • R) * A - ((b^2:ℝ):ℂ) • R) := by
  rw [sub_mul,smul_mul_assoc,one_mul,sub_mul,smul_mul_assoc,
    mul_sub,mul_smul_comm,mul_one,mul_sub,mul_smul_comm,mul_one,
    smul_sub,smul_smul,mul_smul_comm,smul_mul_assoc,Complex.ofReal_pow,sq]

variable [Fintype ι]

/-- The second moment minus the square of the first moment is a sum of
sandwiches. In contrast with the reciprocal case each reading can have
either sign, including zero. -/
theorem variance_sum (ht : ∑ i, P i = 1) (r : ι → ℝ) :
    ∑ i, LaunchJensen.deviation P r i * P i * LaunchJensen.deviation P r i =
      weighted Finset.univ P (fun i => r i ^ 2) -
        weighted Finset.univ P r * weighted Finset.univ P r := by
  simp_rw [LaunchJensen.deviation,spread]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,ht,mul_one,← Finset.mul_sum,← Finset.sum_mul]
  simp only [LaunchJensen.average,weighted]
  abel

variable [CompleteSpace E]

theorem variance_action (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1)
    (hv : weighted Finset.univ P r * weighted Finset.univ P r =
      weighted Finset.univ P (fun i => r i ^ 2)) (i : ι) :
    P i * weighted Finset.univ P r = (r i : ℂ) • P i := by
  have hz : P i * LaunchJensen.deviation P r i = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have he : ∑ j, (⟪LaunchJensen.deviation P r j x,
        P j (LaunchJensen.deviation P r j x)⟫_ℂ).re = 0 := by
      have h := congrArg (fun A : Op E => (⟪x,A x⟫_ℂ).re) (variance_sum ht r)
      dsimp only at h
      rw [hv,sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,Complex.zero_re,
        ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum] at h
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro j _
      rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
      exact congrArg Complex.re ((LaunchJensen.deviation_self ha r j).isSymmetric _ _)
    rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply]
    apply kills_of_form (ha i) (hp i)
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => hp j (LaunchJensen.deviation P r j x))).mp he i (Finset.mem_univ _)
  rw [LaunchJensen.deviation,mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at hz
  exact hz

theorem variance_all (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1)
    (hv : weighted Finset.univ P r * weighted Finset.univ P r =
      weighted Finset.univ P (fun i => r i ^ 2)) (hne : r i ≠ r j) :
    P i * P j = 0 := by
  have hj := congrArg star (variance_action ha hp ht hv j)
  rw [star_mul,(weighted_self ha _ _).star_eq,(ha j).star_eq,star_smul,
    Complex.star_def,Complex.conj_ofReal,(ha j).star_eq] at hj
  have h : (r i : ℂ) • (P i * P j) = (r j : ℂ) • (P i * P j) := by
    rw [← smul_mul_assoc,← variance_action ha hp ht hv i,mul_assoc,hj,mul_smul_comm]
  by_contra hz
  exact hne (Complex.ofReal_injective (smul_left_injective ℂ hz h))

#print axioms variance_sum
#print axioms variance_action
#print axioms variance_all
end ADM.Slice.Cone
