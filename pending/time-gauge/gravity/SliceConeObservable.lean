import SliceConeClassification

/-! # Every function of the closed normal field acts centrally on the outcome algebra -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Cone
open Pair Ensemble
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P : ι → Op E} {F : ι → Frame} {i j i₀ : ι} {z : Jet} {h : ℝ}
  {l : Cov}

/-- We permit complex functions of a geometry label, without any boundedness
or regularity condition on their formal domain since the family is finite. -/
def observable (F : ι → Frame) (P : ι → Op E) (f : (↥(Multi.common F) → V) → ℂ) :=
  ∑ i, f (Label F i) • P i

variable {f g : (↥(Multi.common F) → V) → ℂ}

omit [CompleteSpace E] in
theorem Compatible.left (ho : Compatible F P) (ht : ∑ i, P i = 1)
    (f : (↥(Multi.common F) → V) → ℂ) (j : ι) :
    observable F P f * P j = f (Label F j) • P j := by
  rw [observable,Finset.sum_mul]
  calc
    _ = ∑ i, f (Label F j) • (P i * P j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_mul_assoc]
      by_cases h : P i * P j = 0
      · rw [h,smul_zero,smul_zero]
      · rw [ho i j h]
    _ = _ := by rw [← Finset.smul_sum,← Finset.sum_mul,ht,one_mul]

omit [CompleteSpace E] in
theorem Compatible.right (ho : Compatible F P) (ht : ∑ i, P i = 1)
    (f : (↥(Multi.common F) → V) → ℂ) (j : ι) :
    P j * observable F P f = f (Label F j) • P j := by
  rw [observable,Finset.mul_sum]
  calc
    _ = ∑ i, f (Label F j) • (P j * P i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_smul_comm]
      by_cases h : P j * P i = 0
      · rw [h,smul_zero,smul_zero]
      · rw [← ho j i h]
    _ = _ := by rw [← Finset.smul_sum,← Finset.mul_sum,ht,mul_one]

omit [CompleteSpace E] in
theorem Compatible.product (ho : Compatible F P) (ht : ∑ i, P i = 1)
    (f g : (↥(Multi.common F) → V) → ℂ) :
    observable F P f * observable F P g = observable F P (f*g) := by
  rw [show observable F P g = ∑ i, g (Label F i) • P i from rfl,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_smul_comm,ho.left ht,smul_smul,Pi.mul_apply,mul_comm]

theorem central (ha : ∀ i, IsSelfAdjoint (P i)) (hp : ∀ i x, 0 ≤ (⟪x,P i x⟫_ℂ).re)
    (ht : ∑ i, P i = 1) (hh : h ≠ 0) (he : Exact F i₀ P h)
    (f g : (↥(Multi.common F) → V) → ℂ) :
    (∀ j, Commute (observable F P f) (P j)) ∧
    Commute (observable F P f) (observable F P g) := by
  have ho := (exact_iff ha hp ht hh).mp he
  exact ⟨fun j => (ho.left ht f j).trans (ho.right ht f j).symm,
    (ho.product ht f g).trans ((congrArg (observable F P) (mul_comm f g)).trans
      (ho.product ht g f).symm)⟩
#print axioms Compatible.left
#print axioms Compatible.right
#print axioms Compatible.product
#print axioms central

end Cone

end ADM.Slice
