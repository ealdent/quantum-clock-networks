import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Finset
open scoped ComplexConjugate
namespace DirectionalTransfer

variable {A B : Type} [Fintype A] [Fintype B]

def quad (K : A → B → ℂ) (x : A × A) (y : B × B) : ℝ :=
  (K x.1 y.1 * conj (K x.2 y.1) * K x.2 y.2 * conj (K x.1 y.2)).re

def purity (K : A → B → ℂ) : ℝ := ∑ x, ∑ y, quad K x y

theorem normExpansion (K : A → B → ℂ) :
    purity K = ∑ x : A × A, Complex.normSq (∑ b, K x.1 b * conj (K x.2 b)) := by
  apply sum_congr rfl
  intro x _
  let z := ∑ b, K x.1 b * conj (K x.2 b)
  have aux : Complex.normSq z = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [aux]
  dsimp only [z]
  rw [map_sum, sum_mul, Fintype.sum_prod_type, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro j _
  unfold quad
  simp only [map_mul, starRingEnd_self_apply]
  congr 1
  ring

theorem complementary (K : A → B → ℂ) :
    purity (fun y x => K x y) = purity K := by
  unfold purity
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold quad
  congr 1
  ring

theorem reverse (K : A → B → ℂ) :
    purity (fun y x => conj (K x y)) = purity K := by
  rw [← complementary K]
  unfold purity
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold quad
  rw [← Complex.conj_re (K j.1 i.1 * conj (K j.1 i.2) * K j.2 i.2 * conj (K j.2 i.1))]
  simp only [map_mul, starRingEnd_self_apply]

/- Project onto the identity sector of the target. A normalized local
    unitary basis is specified by its exact second moment. -/
variable {L P : Type} [Fintype L] [Fintype P] [DecidableEq L]
theorem twirl (x : P → L → ℂ) (coeff : L → ℂ) (factor : ℂ)
    (moment : ∀ j k, ∑ i, x i j * conj (x i k) = if j=k then factor else 0) :
    ∑ i, (∑ j, x i j * coeff j) * conj (∑ k, x i k * coeff k) =
    ∑ j, factor * (coeff j * conj (coeff j)) := by
  calc
    _ = ∑ i, ∑ j, ∑ k, x i j * conj (x i k) * (coeff j * conj (coeff k)) := by
      apply sum_congr rfl
      intro i _
      rw [map_sum, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [map_mul]
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      simp_rw [← sum_mul, moment]
      simp

omit [Fintype A] [Fintype B] in
theorem spill (α q normSq : ℝ) (identity : q = α^2+normSq) (pos : 0 ≤ normSq) :
    α-q ≤ α*(1-α) := by nlinarith

theorem supplied (z : A → ℝ) (weight : A → ℝ) (α : ℝ)
    (w : ∀ i, 0 ≤ weight i) (norm : ∑ i, weight i = 1) (trace : ∑ i, weight i*z i = α) :
    α - ∑ i, weight i*(z i)^2 ≤ α*(1-α) := by
  have var : 0 ≤ ∑ i, weight i * (z i-α)^2 :=
    sum_nonneg (fun i _ => mul_nonneg (w i) (sq_nonneg _))
  have h : ∀ i, weight i * (z i-α)^2 =
      weight i * (z i)^2 - 2*α*(weight i*z i) + α^2*weight i := by
    intro i
    ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, trace, norm] at var
  nlinarith

/-- Entropy arithmetic. The entropy inequalities and purity substitutions
    in the accompanying note are inputs to these scalar identities. -/
theorem budget (a b ab' ba' mm missing : ℝ)
    (difference : mm = (a+b-ab')-(b+a-ba'))
    (complement : missing = ba'-ab') : mm=missing := by
  linarith

theorem deficit (a b e ab' ba' ee corr : ℝ)
    (chain : corr = ab'+ee-ba') :
    2*e-((a+b-ab')-(b+a-ba')) = (2*e-ee)+corr := by linarith

theorem observed (forward backward lostF lostB visibleF visibleB e : ℝ)
    (budget : forward-backward ≤ 2*e)
    (pos : 0 ≤ lostF)
    (visibility : visibleF=forward-lostF) (hidden : visibleB=backward-lostB) :
    visibleF-visibleB ≤ 2*e+lostB := by linarith

/-- A relative unitary commutes with its own conjugation. -/
theorem transport {R : Type} [Group R] (u v : R) :
    let z := u⁻¹*v
    u*z*u⁻¹ = v*z*v⁻¹ := by
  dsimp
  rw [← mul_assoc u, mul_inv_cancel, one_mul, ← mul_assoc v, mul_assoc (v*u⁻¹),
    mul_inv_cancel, mul_one]

#print axioms normExpansion
#print axioms complementary
#print axioms reverse
#print axioms twirl
#print axioms spill
#print axioms supplied
#print axioms budget
#print axioms deficit
#print axioms observed
#print axioms transport
end DirectionalTransfer
