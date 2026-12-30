import ModularTime.TwoBands

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Extra

def prefixMatch (x u : I → ℝ) (b : ℝ) (m : ℕ) :=
  ∀ k < m, ∑ i, u i * x i ^ k = b * 0^k

variable {x u c d q : I → ℝ} {b z : ℝ} {m : ℕ}

omit [DecidableEq I] in
theorem lift_weights (l : ∀ i, 0 < q i) (n : ∑ i, q i = 1) (v : ∑ i, u i^2/q i = 1) :
    ∃ c d : I → ℝ, unit c ∧ unit d ∧ (∀ i, d i^2 = q i) ∧
       (fun i => d i*c i) = u := by
  let d := fun i => Real.sqrt (q i)
  let c := fun i => u i/d i
  have p (i) : d i ≠ 0 := (Real.sqrt_pos.mpr (l i)).ne'
  have e (i) : d i^2 = q i := Real.sq_sqrt (l i).le
  refine ⟨c,d,?_,?_,e,funext fun i => mul_div_cancel₀ _ (p i)⟩
  · unfold unit c
    simp only [div_pow,e,v]
  unfold unit
  simp only [e,n]

omit [DecidableEq I] in
theorem test (k : ℕ) (z : ℝ) :
    whole x d z ((fun i => c i * x i ^ k),0) =
      ((fun i => c i * x i ^ (k+1)),-z * ∑ i, d i * c i * x i ^ (k+1)) := by
  apply Prod.ext
  · funext i
    simp [whole,subtract,pow_succ]
    ring
  simp only [whole,subtract,mul_zero,zero_mul,sub_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

omit [DecidableEq I] in
theorem first (w : prefixMatch x (fun i => d i*c i) b m) (z : ℝ)
    {k : ℕ} (h : k < m) : (whole x d z)^[k] (c,0) =
      ((fun i => c i * x i ^ k),0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (Nat.lt_of_succ_lt h),test,w _ h]
    simp

omit [DecidableEq I] in
theorem escape (w : prefixMatch x (fun i => d i*c i) b m)
    (e : ¬ prefixMatch x (fun i => d i*c i) b (m+1))
    (l : 0 < m) (t : z ≠ 0) :
    ((whole x d z)^[m] (c,0)).2 ≠ 0 := by
  cases m with
  | zero => contradiction
  | succ k =>
    rw [Function.iterate_succ_apply',first w z (Nat.lt_succ_self _),test]
    intro h
    apply e
    intro j r
    rcases Nat.lt_succ_iff_lt_or_eq.mp r with f|rfl
    · exact w _ f
    simp only [zero_pow (Nat.succ_ne_zero _),mul_zero]
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr t)

end Extra

end ModularTime.Krylov
end
