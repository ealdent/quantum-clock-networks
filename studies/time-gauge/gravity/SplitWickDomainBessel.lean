import SplitWickDomainMatrix
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Bounded polynomial columns and their tails -/
noncomputable section
namespace ADM.SplitWick.Domain
open Grid Wave Filter Topology
open scoped ComplexConjugate
set_option maxHeartbeats 650000
variable {β κ : Type}

theorem weight_ge_one {σ : Type} (n : σ →₀ ℕ) : 1 ≤ weight n := by
  classical
  rw [weight,Finsupp.prod]
  induction n.support using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos (n i)) ih

theorem adjoint_sum (S : Finset ((β × κ) →₀ ℕ)) (c : ((β × κ) →₀ ℕ) → ℂ)
    (w : Poly β κ) :
    gram (∑ i ∈ S, c i • basis i) w = ∑ i ∈ S, conj (c i) * gram (basis i) w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [gram]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,gram_add_left,gram_smul_left,ih]

private theorem norm_sum (S : Finset ((β × κ) →₀ ℕ)) (c : ((β × κ) →₀ ℕ) → ℂ) :
    gram (∑ i ∈ S, c i • basis i) (∑ i ∈ S, c i • basis i) =
      (∑ i ∈ S, Complex.normSq (c i):ℝ) := by
  classical
  rw [adjoint_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←gram_symm (basis i),adjoint_sum]
  simp only [basis_gram,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,hi,if_true,
    starRingEnd_self_apply]
  rw [mul_comm,Complex.mul_conj]

theorem bessel {B : Form β κ} {v : Poly β κ} (hb : BoundedColumn B v) :
    Summable (fun n => Complex.normSq (B (basis n) v)) := by
  obtain ⟨D,hD⟩ := hb
  let c (i : (β × κ) →₀ ℕ) := B (basis i) v
  apply summable_of_sum_le (c:=max D 0) (fun _ => Complex.normSq_nonneg _)
  intro S
  let r := ∑ i ∈ S, Complex.normSq (c i)
  have hv : B (∑ i ∈ S, c i • basis i) v = (r:ℂ) := by
    rw [map_sum,LinearMap.sum_apply]
    unfold r
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul,mul_comm]
    exact Complex.mul_conj (c i)
  have hd := hD (∑ i ∈ S, c i • basis i)
  rw [hv,norm_sum,Complex.ofReal_re,Complex.normSq_ofReal] at hd
  change r ≤ max D 0
  by_cases hr : 0 < r
  · exact (le_of_mul_le_mul_right hd hr).trans (le_max_left _ _)
  exact (not_lt.mp hr).trans (le_max_right _ _)

theorem finite_tail {B : Form β κ} {v : Poly β κ} (hb : BoundedColumn B v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset ((β × κ) →₀ ℕ), ∀ n ∉ S, ‖B (basis n) v‖ < ε := by
  have hh := (bessel hb).tendsto_cofinite_zero.eventually_lt_const (pow_pos he 2)
  have hf : Set.Finite {n | ¬ Complex.normSq (B (basis n) v) < ε ^ 2} := hh
  refine ⟨hf.toFinset,fun n hn => ?_⟩
  have hl : Complex.normSq (B (basis n) v) < ε ^ 2 := not_not.mp (mt hf.mem_toFinset.mpr hn)
  rw [Complex.normSq_eq_norm_sq] at hl
  exact lt_of_pow_lt_pow_left₀ 2 he.le hl

#print axioms weight_ge_one
#print axioms adjoint_sum
#print axioms bessel
#print axioms finite_tail
end ADM.SplitWick.Domain
