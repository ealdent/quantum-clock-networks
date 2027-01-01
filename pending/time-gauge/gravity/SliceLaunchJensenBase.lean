import SliceResolveEstimate

/-! # The sum of positive terms behind the reciprocal POVM inequality -/
noncomputable section
namespace ADM.Slice.LaunchJensen
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1250000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {r : ι → ℝ}

def average (P : ι → Op E) (r : ι → ℝ) : Op E := ∑ i, (r i : ℂ) • P i

def reciprocal (P : ι → Op E) (r : ι → ℝ) : Op E := ∑ i, (r i : ℂ)⁻¹ • P i

def deviation (P : ι → Op E) (r : ι → ℝ) (i : ι) : Op E :=
  average P r - (r i : ℂ) • (1 : Op E)

private theorem expand (A R : Op E) {c : ℂ} (hc : c ≠ 0) :
    c⁻¹ • ((A - c • (1 : Op E)) * R * (A - c • (1 : Op E))) =
      A * (c⁻¹ • R) * A - A * R - (R * A - c • R) := by
  rw [sub_mul,smul_mul_assoc,one_mul,sub_mul,smul_mul_assoc,
    mul_sub,mul_smul_comm,mul_one,mul_sub,mul_smul_comm,mul_one,
    smul_sub,smul_sub,inv_smul_smul₀ hc,inv_smul_smul₀ hc,
    mul_smul_comm,smul_mul_assoc]

/-- Operator identity without any commutation between the effects. -/
theorem expansion (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i) :
    ∑ i, (r i : ℂ)⁻¹ • (deviation P r i * P i * deviation P r i) =
      average P r * reciprocal P r * average P r - average P r := by
  have h (i : ι) := expand (average P r) (P i) (Complex.ofReal_ne_zero.mpr (hr i).ne')
  simp_rw [deviation,h]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,ht,
    mul_one,one_mul,← average,← reciprocal,sub_self,sub_zero]

variable [CompleteSpace E]

theorem average_self (ha : ∀ i, IsSelfAdjoint (P i)) (r : ι → ℝ) :
    IsSelfAdjoint (average P r) := by
  rw [IsSelfAdjoint,average,star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,(ha i).star_eq]

theorem reciprocal_self (ha : ∀ i, IsSelfAdjoint (P i)) (r : ι → ℝ) :
    IsSelfAdjoint (reciprocal P r) := by
  simpa only [average,reciprocal,Complex.ofReal_inv] using
    average_self ha (fun i => (r i)⁻¹)

theorem average_reciprocal (ha : ∀ i, IsSelfAdjoint (P i))
    (h : reciprocal P r * average P r = 1) : average P r * reciprocal P r = 1 := by
  have he := congrArg star h
  rwa [star_mul,(average_self ha r).star_eq,(reciprocal_self ha r).star_eq,star_one] at he

theorem deviation_self (ha : ∀ i, IsSelfAdjoint (P i)) (r : ι → ℝ) (i : ι) :
    IsSelfAdjoint (deviation P r i) := by
  rw [IsSelfAdjoint,deviation,star_sub,(average_self ha r).star_eq,star_smul,
    Complex.star_def,Complex.conj_ofReal,star_one]

/-- This exact identity also applies away from equality. -/
theorem variance (ha : ∀ i, IsSelfAdjoint (P i))
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i) (x : E) :
    ∑ i, (r i)⁻¹ * (⟪deviation P r i x,P i (deviation P r i x)⟫_ℂ).re =
      (⟪x,(average P r * reciprocal P r * average P r - average P r) x⟫_ℂ).re := by
  rw [← expansion ht hr,ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  exact congrArg (fun z : ℂ => (r i)⁻¹ * z.re)
    ((deviation_self ha r i).isSymmetric _ _)

theorem term_bound (ha : ∀ i, IsSelfAdjoint (P i))
    (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hr : ∀ i, 0 < r i) (i : ι) (x : E) :
    (r i)⁻¹ * ‖P i (deviation P r i x)‖^2 ≤
      (⟪x,(average P r * reciprocal P r * average P r - average P r) x⟫_ℂ).re := by
  let D : Resolve.Detector ι E := ⟨r,P,ht,hp,ha⟩
  have h := D.event_sq_le {i} (deviation P r i x)
  rw [Resolve.Detector.event,Finset.sum_singleton] at h
  rw [← variance ha ht hr]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hr i).le)).trans
    (Finset.single_le_sum (fun j _ => mul_nonneg (inv_nonneg.mpr (hr j).le) (hp j (deviation P r j x)))
      (Finset.mem_univ i))

#print axioms expansion
#print axioms average_reciprocal
#print axioms variance
#print axioms term_bound
end ADM.Slice.LaunchJensen
