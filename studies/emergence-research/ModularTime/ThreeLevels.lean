import ModularTime.Tilted
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

open Extra

variable {α p W : ℝ} {x q : I → ℝ}

omit [DecidableEq I] in
/-- Exact realization with the chosen relative energies and populations. -/
theorem synthesize (ha : 0 < α) (hp : 0 < p) (w : p < 1)
    (a : ∀ i, 0 ≤ x i) (k : ∀ i, 0 < q i) (n : ∑ i, q i = 1)
    (h : α/p * (∑ i, q i * x i ^ 2) < variance x q) :
    ∃ s, 0 < s ∧ setup (energy x s) q α p 2 := by
  let b := √(α/p)
  have l : 0 < α/p := div_pos ha hp
  have v : 0 < variance x q := lt_of_le_of_lt
    (mul_nonneg l.le (sum_nonneg fun i _ => mul_nonneg (k i).le (sq_nonneg _))) h
  have r : 0 ≤ mean x q := sum_nonneg fun i _ => mul_nonneg (k i).le (a i)
  have e : b^2 * (variance x q + mean x q ^ 2) < variance x q := by
    rwa [show b^2 = α/p from Real.sq_sqrt l.le,variance,sub_add_cancel,← variance]
  obtain ⟨s,z,t,f,j⟩ := offset v r (Real.sqrt_pos.mpr l) e
  have g := normalized k n rfl f j
  have m : ∀ i, 0 < energy x s i := fun i => add_pos_of_pos_of_nonneg t (a i)
  exact ⟨s,t,extend ha hp w m k n g (by decide) (early n rfl f) (escapes k m g)⟩

def levels (W : ℝ) : Fin 3 → ℝ := ![0,π,W]

def weights3 (W : ℝ) : Fin 3 → ℝ := ![1/2,W/(2*(W+π)),π/(2*(W+π))]

theorem valid (k : odd W) :
    Function.Injective (levels W) ∧
    (∀ i, 0 ≤ levels W i ∧ levels W i ≤ W) ∧
    (∀ i, 0 < weights3 W i) ∧ ∑ i, weights3 W i = 1 := by
  have v : 0 < W := by linarith [k.1,pi_pos]
  have u : π < W := by linarith [k.1,pi_pos]
  refine ⟨?_,?_,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp [levels] at * <;> linarith [pi_pos]
  · intro i
    fin_cases i <;> simp [levels,v.le,pi_pos.le,u.le]
  · intro i
    fin_cases i <;> simp [weights3] <;> positivity
  rw [Fin.sum_univ_three]
  simp [weights3]
  field_simp
  ring

theorem vanish (k : odd W) : null (levels W) (weights3 W) := by
  have g : Complex.exp (W*Complex.I) = -1 := by
    rw [Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos,k.2.1,k.2.2]
    simp
  have r : (W:ℂ)+Real.pi ≠ 0 := by
    exact_mod_cast (show 0 < W+π by linarith [k.1,pi_pos]).ne'
  rw [null,Fin.sum_univ_three]
  simp [levels,weights3,g,Complex.exp_pi_mul_I]
  field_simp
  ring

theorem price_three (k : odd W) (h : α/p * (W+π)^2 < W^2+π^2) :
    α/p * (∑ i, weights3 W i * levels W i ^ 2) < variance (levels W) (weights3 W) := by
  have v : 0 < W := by linarith [k.1,pi_pos]
  have j := pi_pos
  generalize α/p = b at *
  rw [variance,mean,Fin.sum_univ_three,Fin.sum_univ_three]
  simp [levels,weights3]
  field_simp
  linarith

/-- A sharp example at every allowed ratio uses just three internal levels. -/
theorem sharp_three (ha : 0 < α) (hp : 0 < p) (w : p < 1) (k : odd W)
    (h : α/p * (W+π)^2 < W^2+π^2) :
    Function.Injective (levels W) ∧ (∀ i, 0 ≤ levels W i ∧ levels W i ≤ W) ∧
    (∀ i, 0 < weights3 W i) ∧ (∑ i, weights3 W i = 1) ∧ null (levels W) (weights3 W) ∧
    ∃ s, 0 < s ∧ setup (energy (levels W) s) (weights3 W) α p 2 := by
  obtain ⟨j,a,l,n⟩ := valid k
  exact ⟨j,a,l,n,vanish k,synthesize ha hp w (fun i => (a i).1) l n (price_three k h)⟩

end Bandwidth

end ModularTime.Krylov
end
