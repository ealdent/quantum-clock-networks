import ClockFlow.SectorBridge

/-! Trace preservation of a local instrument is preserved by the
change of coordinates and the embedding into the two-cost space. -/
noncomputable section
namespace ClockFlow.Cells
open Matrix Finset
open scoped ComplexConjugate
variable {A L : Type*} [Fintype A] [DecidableEq A] [Fintype L]

theorem complete_iff (K : L → Local A) :
    Complete K ↔ (∑ u, (K u)ᴴ * K u) = 1 := by
  rw [← Matrix.ext_iff]
  simp only [Complete,Matrix.sum_apply,mul_apply,conjTranspose_apply,
    ← starRingEnd_apply,one_apply]

end ClockFlow.Cells

namespace ClockFlow.Rungs
open Matrix Finset Cells
open scoped ComplexConjugate
variable {n : ℕ} {L : Type*} [Fintype L]

theorem sign_sq : signMatrix * signMatrix = (2:ℂ) • (1 : Qubit) := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> norm_num [signMatrix,mul_apply]

theorem sign_herm : signMatrixᴴ = signMatrix := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp [signMatrix]

theorem encode_prod (A B : Qubit) : (encode A)ᴴ * encode B = encode (Aᴴ * B) := by
  simp only [encode,conjTranspose_smul,conjTranspose_mul,sign_herm,star_div₀,star_one,
    star_ofNat,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc signMatrix signMatrix, sign_sq,Matrix.smul_mul,one_mul,
    Matrix.mul_smul,Matrix.mul_smul]
  simp [smul_smul]

theorem encode_complete {K : L → Qubit} (h : Complete K) : Complete (fun u => encode (K u)) := by
  rw [complete_iff] at *
  simp only [encode_prod]
  simp only [encode,← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum]
  rw [h,mul_one,sign_sq,smul_smul]
  norm_num

theorem embed_complete {K : L → Qubit} (h : Complete K) (k : Fin n) :
    Complete (fun u => onSite k (K u)) := by
  intro i j
  have a (u : L) :
      (∑ x, conj (onSite k (K u) x i) * onSite k (K u) x j) =
      if (splitBit k i).2 = (splitBit k j).2 then
        ∑ b, conj (encode (K u) b (splitBit k i).1) * encode (K u) b (splitBit k j).1 else 0 := by
    rw [← Equiv.sum_comp (splitBit k).symm (fun x =>
      conj (onSite k (K u) x i)*onSite k (K u) x j),Fintype.sum_prod_type]
    simp only [onSite,actual_qubit,Equiv.apply_symm_apply,apply_ite conj,map_zero,
      ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    by_cases q : (splitBit k i).2 = (splitBit k j).2 <;> simp [q]
  simp only [a,sum_ite_irrel,sum_const_zero]
  rw [encode_complete h (splitBit k i).1 (splitBit k j).1]
  have e : splitBit k i = splitBit k j ↔ i=j := (splitBit k).injective.eq_iff
  rw [Prod.ext_iff] at e
  split_ifs <;> tauto

end ClockFlow.Rungs
