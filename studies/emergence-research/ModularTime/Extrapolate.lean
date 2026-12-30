import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]

def card (x : I → ℝ) (i : I) :=
  ∏ j ∈ univ.erase i, x j / (x j - x i)

def cost (x q : I → ℝ) := ∑ i, card x i ^ 2 / q i

def moments (x a : I → ℝ) (b : ℝ) :=
  ∀ k : ℕ, k < Fintype.card I → ∑ i, a i * x i ^ k = b * 0^k

variable {x a : I → ℝ} {b : ℝ}

theorem formula (x : I → ℝ) (i : I) :
    eval 0 (Lagrange.basis univ x i) = card x i := by
  rw [Lagrange.basis,eval_prod,card]
  refine prod_congr rfl fun j _ => ?_
  simp [Lagrange.basisDivisor,div_eq_mul_inv]
  rw [← neg_sub (x j) (x i),inv_neg]
  ring

theorem at_zero (p : Function.Injective x) {g : ℝ[X]}
    (k : g.natDegree < Fintype.card I) :
    ∑ i, card x i * g.eval (x i) = g.eval 0 := by
  have h : g.degree < ↑(univ : Finset I).card := by
    rw [card_univ]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast k)
  have e := congrArg (eval 0) (Lagrange.eq_interpolate p.injOn h)
  rw [Lagrange.interpolate_apply,eval_finset_sum] at e
  simpa only [eval_mul,eval_C,formula,mul_comm] using e.symm

omit [DecidableEq I] in
theorem forced (k : moments x a b) {g : ℝ[X]} (h : g.natDegree < Fintype.card I) :
    ∑ i, a i * g.eval (x i) = b * g.eval 0 := by
  simp_rw [eval_eq_sum_range' h,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mul_left_comm,← k j (mem_range.mp hj),mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem interpolated (p : Function.Injective x) :
    moments x a b ↔ ∀ i, a i = b * card x i := by
  constructor
  · intro h i
    have k : (Lagrange.basis univ x i).natDegree < Fintype.card I := by
      rw [Lagrange.natDegree_basis p.injOn (mem_univ _),card_univ]
      exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨i⟩) one_pos
    have e := forced h k
    rw [formula,sum_eq_single i] at e
    · rwa [Lagrange.eval_basis_self p.injOn (mem_univ _),mul_one] at e
    · intro j _ m
      rw [Lagrange.eval_basis_of_ne (Ne.symm m) (mem_univ _),mul_zero]
    simp
  intro e k hk
  have h := at_zero p (g := X^k) (by simpa using hk)
  simp only [eval_pow,eval_X] at h
  simp only [e,mul_assoc,← mul_sum,h]

end ModularTime.Krylov
end
