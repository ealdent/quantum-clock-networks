import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Compare two calibrations of a channel. Use orthogonality to
express membership in the closed polynomial and Laurent spans.
Demand only one forward inclusion, for the first transformed source. -/
noncomputable section
namespace ClockFlow.Calibration
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e x y : E}


def Ahead (U : E ≃ₗᵢ[ℂ] E) (e x : E) :=
  ∀ y, (∀ n : ℕ, inner ℂ ((U^n) e) y = 0) → inner ℂ x y = 0

def Defect (U X : E ≃ₗᵢ[ℂ] E) (e x : E) :=
  ∀ n : ℕ, inner ℂ (X ((U^n) e)) x = 0

structure Test (U X : E ≃ₗᵢ[ℂ] E) (e : E) : Prop where
  one : ‖e‖ = 1
  quiet : ∀ n : ℕ, inner ℂ (U ((U^n) e)) e = 0
  commute : ∀ z, X (U z) = U (X z)
  forward : Ahead U e (X e)
  recover : ∀ u v, (∀ n : ℕ, inner ℂ ((X^n) u) v = 0) →
    (∀ n : ℕ, inner ℂ ((X^n) v) u = 0) → inner ℂ (U u) v = 0

theorem begin_here : Ahead U e e := by
  intro y h
  have d := h 0
  rw [pow_zero] at d
  exact d

theorem Ahead.sub (h : Ahead U e x) (g : Ahead U e y) (c : ℂ) : Ahead U e (x-c • y) := by
  intro w l
  rw [inner_sub_left,inner_smul_left,h w l,g w l,mul_zero,sub_zero]

theorem Defect.sub (h : Defect U X e x) (g : Defect U X e y) (c : ℂ) :
    Defect U X e (x-c • y) := by
  intro n
  rw [inner_sub_right,inner_smul_right,h n,g n,mul_zero,sub_zero]

theorem succ_op (U : E ≃ₗᵢ[ℂ] E) (n : ℕ) (z : E) :
    (U^(n+1)) z = U ((U^n) z) := by rw [pow_succ']; rfl

theorem Ahead.shift (h : Ahead U e x) : Ahead U e (U x) := by
  intro y g
  rw [U.inner_map_eq_flip]
  apply h
  intro n
  rw [← U.inner_map_eq_flip,← succ_op]
  exact g _

namespace Test
variable (h : Test U X e)
include h

theorem transformed (n : ℕ) : Ahead U e (X ((U^n) e)) := by
  induction n with
  | zero => rw [pow_zero]; exact h.forward
  | succ n ih => rw [succ_op,h.commute]; exact ih.shift

theorem preserve (d : Ahead U e x) : Ahead U e (X x) := by
  intro y g
  rw [X.inner_map_eq_flip]
  apply d
  intro n
  rw [← X.inner_map_eq_flip]
  exact h.transformed n y g

theorem probe (g : Defect U X e x) (d : Ahead U e y) (n : ℕ) :
    inner ℂ ((X^(n+1)) y) x = 0 := by
  have u : Ahead U e ((X^n) y) := by
    induction n with
    | zero => rw [pow_zero]; exact d
    | succ n ih => rw [succ_op]; exact h.preserve ih
  rw [succ_op,X.inner_map_eq_flip]
  exact u _ fun j => (X.inner_map_eq_flip _ _).symm.trans (g j)

end Test
end ClockFlow.Calibration
