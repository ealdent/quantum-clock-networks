import SplitPathTriangle
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Intervals

/-! # Sorting Taylor monomials by left and right multiplication -/
noncomputable section
namespace ADM.Split.Finite.Path
open Filter Finset
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Left multiplication by A and right multiplication by B commute exactly,
even at a cutoff at which A and B fail to commute. -/
def sorted (A B : Slice.Pair.Op H) (n : ℕ) : Slice.Pair.Op H :=
  ((LinearMap.mulRight ℂ B + LinearMap.mulLeft ℂ A)^n) 1

theorem sorted_zero (A B : Slice.Pair.Op H) : sorted A B 0 = 1 := by
  rw [sorted,pow_zero,Module.End.one_apply]

theorem sorted_succ (A B : Slice.Pair.Op H) (n : ℕ) :
    sorted A B (n+1) = A * sorted A B n + sorted A B n * B := by
  simp only [sorted,pow_succ',Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.mulRight_apply,LinearMap.mulLeft_apply,add_comm]

private theorem coeff_choose (n k : ℕ) (h : k ≤ n) :
    coefficient n * (n.choose k : ℂ) = coefficient k * coefficient (n-k) := by
  rw [coefficient,coefficient,coefficient,Nat.cast_choose ℂ h,
    show (-Complex.I)^n = (-Complex.I)^k * (-Complex.I)^(n-k) by
      rw [←pow_add,Nat.add_sub_of_le h]]
  have hn : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

theorem sorted_weight (A B : Slice.Pair.Op H) (n : ℕ) :
    coefficient n • sorted A B n =
      ∑ k ∈ range (n+1), (coefficient k * coefficient (n-k)) • (A^(n-k) * B^k) := by
  rw [sorted,(LinearMap.commute_mulLeft_right (R:=ℂ) A B).symm.add_pow,
    LinearMap.sum_apply,Finset.smul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [LinearMap.pow_mulRight,LinearMap.pow_mulLeft,←(Nat.cast_commute (n.choose k) _).eq,
    ←nsmul_eq_mul,←Nat.cast_smul_eq_nsmul ℂ,LinearMap.smul_apply,Module.End.mul_apply,
    LinearMap.mulLeft_apply,LinearMap.mulRight_apply,mul_one,smul_smul,
    coeff_choose n k (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem triangle_sorted (A B : Slice.Pair.Op H) (n : ℕ) :
    triangle A B n = ∑ k ∈ range n, coefficient k • sorted A B k := by
  simp only [triangle,sectionOp,Finset.sum_mul,smul_mul_assoc,Finset.smul_sum,smul_smul,
    sorted_weight]
  exact (sum_range_diag_flip n (fun i k => (coefficient i * coefficient k) •
    (A^k * B^i))).symm

#print axioms sorted
#print axioms sorted_zero
#print axioms sorted_succ
#print axioms sorted_weight
#print axioms triangle_sorted
end ADM.Split.Finite.Path
