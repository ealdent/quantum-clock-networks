import ModularTime.Cyclic

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

variable [Nontrivial I]
  {y x q : I → ℝ} {o : I} {α p : ℝ}

theorem possible (a : y o = 0) (u : ∀ j, j ≠ o → 0 < y j) (j : Function.Injective y)
    (l : ∀ i, 0 < q i) (n : ∑ i, q i = 1) (ha : 0 < α) (hp : 0 < p) :
    (∃! s, 0 < s ∧ has_reading (energy y s) q (Real.sqrt (α/p))) ↔ α/p < q o := by
  have r : 0 < α/p := by positivity
  have h (s : ℝ) : (0 < s ∧ has_reading (energy y s) q (Real.sqrt (α/p))) ↔
      0 < s ∧ cost (energy y s) q = 1/(α/p) := by
    apply and_congr_right
    intro w
    have b (i) : 0 < energy y s i := add_pos_of_pos_of_nonneg w (ge_zero a u _)
    have v := (Real.sqrt_pos.mpr r).ne'
    conv_rhs => rw [eq_div_iff r.ne',mul_comm,← Real.sq_sqrt r.le]
    exact ⟨only (distinct j s) b v,realizes (distinct j s) b v l n⟩
  simp_rw [h]
  rw [fits a u j l,one_div_lt_one_div (l o) r]

def model (x q : I → ℝ) (α p : ℝ) :=
  ∃ c d : I → ℝ, ∃ z : ℝ, ∃ g : Space I,
    unit c ∧ unit d ∧ (∀ i, d i^2 = q i) ∧
    dot g g = 1 ∧ dot g (c,0)^2 = α ∧
    (∀ i, g.1 i = Real.sqrt p*d i) ∧ dot (g.1,0) (g.1,0) = p ∧
    (∀ v, 0 ≤ dot v (whole x d z v)) ∧
    (∀ v, whole x d z v = 0 ↔ ∃ b : ℝ, v = b • g) ∧
    (∀ v, v ∈ readings x c d z ↔ v.2 = 0) ∧
    (∀ v, (whole x d z (v,0)).1 = fun i => x i * v i)

omit [Nontrivial I] in
theorem build [Nonempty I] (a : 0 < α) (v : 0 < p) (w : p < 1)
    (j : Function.Injective x) (l : ∀ i, 0 < x i)
    (h : has_reading x q (Real.sqrt (α/p))) : model x q α p := by
  obtain ⟨c,d,n,r,t,m⟩ := h
  have e : Real.sqrt p ^ 2 + Real.sqrt (1-p) ^ 2 = 1 := by
    rw [Real.sq_sqrt v.le,Real.sq_sqrt (by linarith)]
    ring
  obtain ⟨z,b,k⟩ := probabilities m r e
  have q0 := (Real.sqrt_pos.mpr (sub_pos.mpr w)).ne'
  rw [Real.sq_sqrt v.le] at k
  refine ⟨c,d,Real.sqrt p/Real.sqrt (1-p),state d (Real.sqrt p) (Real.sqrt (1-p)),
    n,r,fun i => (t i).2,z,?_,fun _ => rfl,k,nonnegative l _ _,kernel l q0,
    generated j (fun i => (t i).1) m _,compressed _ _ _⟩
  rw [b,mul_pow,Real.sq_sqrt v.le,Real.sq_sqrt (div_nonneg a.le v.le),mul_div_cancel₀ _ v.ne']

/-- Exact realization, including a positive Hamiltonian with
one-dimensional zero space and the correct generated subspace. -/
theorem construct (a : y o = 0) (u : ∀ j, j ≠ o → 0 < y j) (j : Function.Injective y)
    (l : ∀ i, 0 < q i) (n : ∑ i, q i = 1)
    (ha : 0 < α) (hp : 0 < p) (v : p < 1) (w : α/p < q o) :
    ∃ s, 0 < s ∧ model (energy y s) q α p := by
  obtain ⟨s,⟨h,k⟩,_⟩ := (possible a u j l n ha hp).mpr w
  exact ⟨s,h,build ha hp v (distinct j s)
    (fun _ => add_pos_of_pos_of_nonneg h (ge_zero a u _)) k⟩

end ModularTime.Krylov
end
