import ClockFlow.Peaks
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! The unique interpolation coefficients on the alternating extrema
supply precisely the missed low powers, up to and excluding distance d. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Polynomial
variable {m : ℕ} {t : ℝ}

theorem interpolate (hm : 0 < m) (t : ℝ) {k : ℕ} (hk : k ≤ m) :
    ∑ i : Fin (m+1), grid i ^ k * lagrange i t = t ^ k := by
  let f := fun i : Fin (m+1) =>
    C (grid i ^ k / factor i (grid i)) * ∏ j ∈ univ.erase i, (X-C (grid j))
  let p : ℝ[X] := X^k - ∑ i, f i
  have degree : natDegree p ≤ m := by
    refine (natDegree_sub_le _ _).trans (max_le (by rwa [natDegree_X_pow]) ?_)
    apply natDegree_sum_le_of_forall_le
    intro i _
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    simp [card_erase_of_mem]
  have calc_eval (x : ℝ) : eval x p = x^k - ∑ i : Fin (m+1), grid i^k * lagrange i x := by
    simp only [p,f,eval_sub,eval_pow,eval_X,eval_finset_sum,eval_mul,eval_C,eval_prod]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [lagrange,show (∏ j ∈ univ.erase i, (x-grid j)) = factor i x by rfl]
    ring
  have zero : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (grid_decreases hm).injective
    · intro i
      rw [calc_eval,sum_eq_single i]
      · have a := grid_sign hm i
        have b : factor i (grid i) ≠ 0 := right_ne_zero_of_mul a.ne'
        rw [lagrange,div_self b,mul_one,sub_self]
      · intro j _ ne
        have e : factor j (grid i) = 0 :=
          prod_eq_zero (mem_erase.mpr ⟨Ne.symm ne,mem_univ _⟩) (sub_self _)
        simp [lagrange,e]
      simp
    rw [Fintype.card_fin]
    exact Nat.lt_succ_of_le degree
  have at_t := calc_eval t
  rw [zero,eval_zero] at at_t
  exact (sub_eq_zero.mp at_t.symm).symm

theorem exact_moments (hm : 0 < m) (t : ℝ) :
    Mixed grid (fun j : Fin (m+1) => -lagrange j t) t 1 m := by
  intro k h
  simp only [mul_neg,sum_neg_distrib,interpolate hm t h,neg_mul,one_mul]

theorem mass_sum (hm : 0 < m) (t : ℝ) :
    ∑ i : Fin (m+1), wave m (grid i) * lagrange i t = wave m t := by
  simpa using (exact_moments hm t).filter

theorem missed (ht : 1 < t) :
    ¬ Mixed grid (fun j : Fin (m+1) => -lagrange j t) t 1 (m+1) := by
  intro h
  have q := h.products (nodes m) (k := 0) (by simpa using count m)
  have e (j : Fin (m+1)) : grid j ∈ nodes m :=
    mem_image.mpr ⟨j.val,mem_range.mpr j.isLt,rfl⟩
  have z (j : Fin (m+1)) : (∏ v ∈ nodes m, (grid j-v)) = 0 :=
    prod_eq_zero (e j) (sub_self _)
  have nz : 0 < ∏ v ∈ nodes m, (t-v) := prod_pos fun _ hv => sub_pos.mpr ((node_le hv).trans_lt ht)
  simp [z,nz.ne'] at q

end ClockFlow.Distance
