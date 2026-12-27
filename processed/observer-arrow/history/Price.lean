import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

noncomputable section
open Finset
open scoped InnerProductSpace
namespace HistoryPrice
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squared norm of the component left after projection onto a unit ray. -/
theorem radial (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖v - ⟪u,v⟫_ℝ • u‖^2 = 1 - ⟪u,v⟫_ℝ^2 := by
  rw [norm_sub_sq_real, hv, real_inner_smul_right, real_inner_comm v u,
    norm_smul, hu, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem rotated (D : V →ₗ[ℝ] V) (short : ∀ v, ‖D v‖ ≤ ‖v‖)
    (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (correct : D u = 0) :
    ‖D v‖^2 ≤ 1 - ⟪u,v⟫_ℝ^2 := by
  have h := short (v - ⟪u,v⟫_ℝ • u)
  rw [map_sub, map_smul, correct, smul_zero, sub_zero] at h
  rw [← radial u v hu hv]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- u is the prediction from an outside witness. v is the actual sign
    on the common state. The overlap is one minus twice their error. -/
theorem outside (D : V →ₗ[ℝ] V) (short : ∀ v, ‖D v‖ ≤ ‖v‖)
    (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (correct : D u = 0)
    (e : ℝ) (agreement : ⟪u,v⟫_ℝ = 1-2*e) :
    ‖D v‖^2/2 ≤ 2*e*(1-e) := by
  have h := rotated D short u v hu hv correct
  rw [agreement] at h
  nlinarith

theorem approximate (D : V →ₗ[ℝ] V) (short : ∀ v, ‖D v‖ ≤ ‖v‖)
    (u v : V) (e : ℝ) (error : ‖v-u‖^2 = 4*e) :
    ‖D v‖ ≤ ‖D u‖ + 2*Real.sqrt e := by
  have a : 0 ≤ e := by nlinarith [sq_nonneg ‖v-u‖]
  have b : ‖v-u‖ ≤ 2*Real.sqrt e := by
    nlinarith [Real.sq_sqrt a, Real.sqrt_nonneg e]
  have h := short (v-u)
  rw [map_sub] at h
  have j := norm_add_le (D u) (D v - D u)
  rw [add_sub_cancel] at j
  linarith

theorem price {I : Type} [Fintype I] (D : V →ₗ[ℝ] V) (short : ∀ v, ‖D v‖ ≤ ‖v‖)
    (p cost : I → ℝ) (u v : I → V) (nonneg : ∀ i, 0 ≤ p i)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (ok : ∀ i, D (u i) = 0)
    (binary : ∀ i, 1-⟪u i,v i⟫_ℝ^2 ≤ cost i) :
    (∑ i, p i * ‖D (v i)‖^2) ≤ ∑ i, p i * cost i := by
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (nonneg i)
  exact (rotated D short _ _ (hu i) (hv i) (ok i)).trans (binary i)

theorem budget (n : ℕ) (S d : ℕ → ℝ)
    (increment : ∀ i < n, 2*d i ≤ S (i+1)-S i) :
    2*(∑ i ∈ range n, d i) ≤ S n - S 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linarith [ih (fun i h => increment i (by omega)), increment k (by omega)]

#print axioms radial
#print axioms rotated
#print axioms outside
#print axioms approximate
#print axioms price
#print axioms budget
end HistoryPrice
