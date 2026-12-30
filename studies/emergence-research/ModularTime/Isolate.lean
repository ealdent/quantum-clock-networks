import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An extreme nonzero frequency survives even when many of the
interior transition frequencies coincide. -/
namespace ModularTime.Dates
open Finset
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]

theorem polynomial (z c : I → ℂ) (h : ∀ n : ℕ, ∑ i, c i * z i ^ (n+1) = 0)
    (S : Finset I) (n : ℕ) :
    ∑ i, c i * z i ^ (n+1) * ∏ j ∈ S, (z i-z j) = 0 := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty => simpa using h n
  | @insert a T ha ih =>
    have eq (i : I) :
        c i * z i ^ (n+1) * ∏ j ∈ insert a T, (z i-z j) =
        c i * z i ^ (n+1+1) * ∏ j ∈ T, (z i-z j) -
        (c i * z i ^ (n+1) * ∏ j ∈ T, (z i-z j)) * z a := by
      rw [prod_insert ha,pow_succ _ (n+1)]
      ring
    simp_rw [eq]
    rw [sum_sub_distrib,← sum_mul,ih,ih,zero_mul,sub_zero]

theorem isolate (z c : I → ℂ) (h : ∀ n : ℕ, ∑ i, c i * z i ^ (n+1) = 0)
    (k : I) (nz : z k ≠ 0)
    (only : ∀ i, c i ≠ 0 → z i = z k → i = k) : c k = 0 := by
  classical
  let S := univ.filter fun i => z i ≠ z k
  have v := polynomial z c h S 0
  rw [sum_eq_single k] at v
  · have p : (∏ j ∈ S, (z k-z j)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (mem_filter.mp hj).2.symm
    exact (mul_eq_zero.mp ((mul_eq_zero.mp v).resolve_right p)).resolve_right (pow_ne_zero _ nz)
  · intro i _ n
    by_cases e : c i = 0
    · simp [e]
    have o : i ∈ S := mem_filter.mpr ⟨mem_univ _,fun u => n (only i e u)⟩
    rw [prod_eq_zero o (sub_self _),mul_zero]
  simp

def frequency (E : I → ℝ) (k : I × I) : ℂ := ↑(E k.1-E k.2) * Complex.I

theorem extreme (E : I → ℝ) (h : Function.Injective E) (u : I → ℂ)
    (active : ∃ i j, i ≠ j ∧ u i ≠ 0 ∧ u j ≠ 0) :
    ∃ k : I × I, k.1 ≠ k.2 ∧ u k.1 ≠ 0 ∧ u k.2 ≠ 0 ∧ frequency E k ≠ 0 ∧
      ∀ l, u l.1 ≠ 0 → u l.2 ≠ 0 → frequency E l = frequency E k → l = k := by
  classical
  obtain ⟨i,j,d,x,y⟩ := active
  let S := univ.filter fun i => u i ≠ 0
  have mem (i) : i ∈ S ↔ u i ≠ 0 := by simp [S]
  have ns : S.Nonempty := ⟨_,(mem i).mpr x⟩
  obtain ⟨a,pa,hi⟩ := exists_max_image S E ns
  obtain ⟨b,pb,lo⟩ := exists_min_image S E ns
  have gap : a ≠ b := by
    intro eq
    subst b
    have m (t) (w : u t ≠ 0) := h (le_antisymm (hi t ((mem t).mpr w)) (lo t ((mem t).mpr w)))
    exact d ((m i x).trans (m j y).symm)
  refine ⟨(a,b),gap,(mem a).mp pa,(mem b).mp pb,?_,?_⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (h.ne gap))) Complex.I_ne_zero
  rintro ⟨v,w⟩ z t l
  have q : E v-E w = E a-E b := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero l)
  have vx := hi v ((mem v).mpr z)
  have wx := lo w ((mem w).mpr t)
  exact Prod.ext (h (by dsimp;linarith)) (h (by dsimp;linarith))

end
end ModularTime.Dates
