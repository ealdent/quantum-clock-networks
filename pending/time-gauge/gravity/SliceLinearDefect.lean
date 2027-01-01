import SliceLinearCertificate

/-! # Quadratic errors in a return measurement -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}
variable {R : Set (Row ι)} {k n : ℕ} {x : Row ι}
variable {B : Submodule ℝ (Row ι)}
variable [DecidableEq ι] (D : Device ι) {ρ : ℝ}

/-- Scale of defects if every pair of different effects has overlap at most ρ. -/
def defect (D : Device ι) (i j : ι) : Op D.H :=
  D.effect i * D.effect j - if i=j then D.effect i else 0

theorem defect_norm (hr : 0 ≤ ρ) (hp : ∀ j k, j ≠ k → ‖D.effect j * D.effect k‖ ≤ ρ)
    (i j : ι) : ‖defect D i j‖ ≤ (Fintype.card ι + 1 : ℝ)*ρ := by
  by_cases he : i=j
  · subst j
    have hu : (∑ j, defect D i j) = 0 := by
      simp only [defect,Finset.sum_sub_distrib,← Finset.mul_sum,D.total,mul_one,
        Finset.sum_ite_eq,Finset.mem_univ,if_true,sub_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hu
    rw [eq_neg_of_add_eq_zero_left hu,norm_neg]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ (Finset.univ.erase i), ρ := by
        apply Finset.sum_le_sum
        intro j hj
        rw [defect,if_neg (Finset.mem_erase.mp hj).1.symm,sub_zero]
        exact hp _ _ (Finset.mem_erase.mp hj).1.symm
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ hr
        exact (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (le_add_of_nonneg_right zero_le_one)
  · rw [defect,if_neg he,sub_zero]
    exact (hp i j he).trans (le_mul_of_one_le_left hr (le_add_of_nonneg_left (by positivity)))

/-- Two possible returns and a quadratic remainder. The diagonal of the
coefficient matrix is exactly zero. -/
theorem sandwich_entry (x : Row ι) (hx : ∀ j, x (j,j) = 0) (i j k : ι) :
    D.effect i * ((x (j,k) : ℂ) • (D.effect j * D.effect k)) * D.effect i =
      (if i=j then (x (i,k) : ℂ) • (D.effect i * D.effect k * D.effect i) else 0) +
      (if i=k then (x (j,i) : ℂ) • (D.effect i * D.effect j * D.effect i) else 0) +
      (x (j,k) : ℂ) • (defect D i j * defect D k i) := by
  by_cases hj : i=j <;> by_cases hk : i=k
  · subst j k
    simp [hx]
  · subst j
    simp only [defect,hk,Ne.symm hk,if_true,if_false,sub_zero,add_zero,sub_mul,
      mul_smul_comm,smul_mul_assoc,mul_assoc,smul_sub]
    abel
  · subst k
    simp only [defect,hj,if_true,if_false,sub_zero,zero_add,mul_sub,
      mul_smul_comm,smul_mul_assoc,mul_assoc,smul_sub]
    abel
  · simp only [defect,hj,hk,Ne.symm hk,if_false,sub_zero,zero_add,
      mul_smul_comm,smul_mul_assoc,mul_assoc]
#print axioms defect_norm
#print axioms sandwich_entry

end Accuracy

end ADM.Slice
