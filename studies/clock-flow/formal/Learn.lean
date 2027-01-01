import ClockFlow.SignalRank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Positive form update for a sequence of probes. This version
does not require the ambient universe to have finite dimension. -/
noncomputable section
namespace ClockFlow.NoisyRank
open Finset Real Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} {T : End ℝ E} {r : ℝ} {a : ℕ → E} {n : ℕ}

structure Covers (r : ℝ) (a : ℕ → E) (n : ℕ) (T : End ℝ E) : Prop where
  pos : 0 < r
  self : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)
  law : ∀ x b, 0 ≤ r * (inner ℝ x (T x) - 2 * inner ℝ x b + ‖b‖ ^ 2) +
    ∑ i ∈ range n, (inner ℝ (a i) b)^2

theorem initial (p : 0 < r) (a : ℕ → E) : Covers r a 0 1 := by
  refine ⟨p,fun _ _ => rfl,fun x b => ?_⟩
  have t := norm_sub_sq_real x b
  rw [range_zero,sum_empty,add_zero,Module.End.one_apply,real_inner_self_eq_norm_sq,← t]
  exact mul_nonneg p.le (sq_nonneg _)

def cost (r : ℝ) (T : End ℝ E) (x : E) := r + inner ℝ x (T x)

def take (r : ℝ) (T : End ℝ E) (x : E) : End ℝ E :=
  T - (cost r T x)⁻¹ • (innerₛₗ ℝ (T x)).smulRight (T x)

theorem take_apply (r : ℝ) (T : End ℝ E) (x y : E) :
    take r T x y = T y - (inner ℝ y (T x) / cost r T x) • T x := by
  simp only [take,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,
    smul_smul,div_eq_inv_mul]
  rw [real_inner_comm (T x) y]
  rfl

namespace Covers
variable (h : Covers r a n T)
include h

theorem positive (x : E) : 0 ≤ inner ℝ x (T x) := by
  have g := h.law x 0
  simp only [inner_zero_right,mul_zero,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,add_zero,sum_const_zero] at g
  exact nonneg_of_mul_nonneg_right g h.pos

theorem price (x : E) : 0 < cost r T x :=
  add_pos_of_pos_of_nonneg h.pos (h.positive _)

theorem step : Covers r a (n+1) (take r T (a n)) := by
  refine ⟨h.pos,fun x y => ?_,fun x b => ?_⟩
  · rw [take_apply,take_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_comm y (T (a n)),h.self x y]
    ring
  let f := inner ℝ x (T (a n)) / cost r T (a n)
  have g := h.law (x - f • a n) b
  simp only [map_sub,map_smul,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right] at g
  rw [real_inner_comm (T x) (a n),h.self x (a n)] at g
  have k : f * (r + inner ℝ (a n) (T (a n))) = inner ℝ x (T (a n)) :=
    div_mul_cancel₀ _ (h.price _).ne'
  rw [sum_range_succ,take_apply,inner_sub_right,real_inner_smul_right]
  change 0 ≤ r * (inner ℝ x (T x) - f * inner ℝ x (T (a n)) - _ + _) + _
  linear_combination g + sq_nonneg (r*f-inner ℝ (a n) b) + (r*f)*k

end Covers
end ClockFlow.NoisyRank
