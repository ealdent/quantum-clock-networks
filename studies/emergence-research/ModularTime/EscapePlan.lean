import ModularTime.FirstFailure

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Extra

def setup (x q : I → ℝ) (α p : ℝ) (m : ℕ) :=
  ∃ c d : I → ℝ, ∃ z : ℝ, ∃ g : Space I,
    unit c ∧ unit d ∧ (∀ i, d i^2 = q i) ∧
    dot g g = 1 ∧ dot g (c,0)^2 = α ∧
    (∀ i, g.1 i = Real.sqrt p*d i) ∧ dot (g.1,0) (g.1,0) = p ∧
    (∀ v, 0 ≤ dot v (whole x d z v)) ∧
    (∀ v, whole x d z v = 0 ↔ ∃ a : ℝ, v = a • g) ∧
    (∀ k < m, ((whole x d z)^[k] (c,0)).2 = 0) ∧
    ((whole x d z)^[m] (c,0)).2 ≠ 0 ∧
    (∀ v, (whole x d z (v,0)).1 = fun i => x i * v i)

variable {α p : ℝ} {m : ℕ} {x q u : I → ℝ}

omit [DecidableEq I] in
theorem extend (a : 0 < α) (v : 0 < p) (w : p < 1)
    (l : ∀ i, 0 < x i) (k : ∀ i, 0 < q i) (n : ∑ i, q i = 1) (e : ∑ i, u i^2/q i = 1)
    (r : 0 < m) (j : prefixMatch x u (Real.sqrt (α/p)) m)
    (f : ¬ prefixMatch x u (Real.sqrt (α/p)) (m+1)) :
    setup x q α p m := by
  obtain ⟨c,d,h,y,i,t⟩ := lift_weights k n e
  rw [← t] at j f
  have g : ∑ i, d i*c i = Real.sqrt (α/p) := by simpa using j 0 r
  have q0 := (Real.sqrt_pos.mpr (sub_pos.mpr w)).ne'
  have o : ∑ i, (Real.sqrt p*d i)*(Real.sqrt p*d i) = p := by
    simp only [← sq,mul_pow,← mul_sum,show ∑ i, d i ^ 2 = 1 from y,mul_one,Real.sq_sqrt v.le]
  refine ⟨c,d,Real.sqrt p/Real.sqrt (1-p),state d (Real.sqrt p) (Real.sqrt (1-p)),
    h,y,i,?_,?_,fun _ => rfl,?_,nonnegative l _ _,kernel l q0,
    fun t k' => ?_,escape j f r (div_ne_zero (Real.sqrt_pos.mpr v).ne' q0),compressed _ _ _⟩
  · simp only [dot,state,o]
    rw [← sq,Real.sq_sqrt (sub_pos.mpr w).le]
    ring
  · simp only [dot,state,mul_zero,add_zero,mul_assoc,← mul_sum,g,mul_pow,
      Real.sq_sqrt v.le,Real.sq_sqrt (div_nonneg a.le v.le),mul_div_cancel₀ _ v.ne']
  · simp [dot,state,o]
  rw [first j _ k']

end Extra

end ModularTime.Krylov
end
