import ClockFlow.OneSide

/-! From two real forms to a reversible filter. The skew operator R
represents the imaginary part of a state. The positive C is its defect
square root. Only the displayed algebraic properties are needed here. -/
noncomputable section
namespace ClockFlow.Arrow
open Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


structure Polar (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  R : E →ₗ[ℝ] E
  C : E →ₗ[ℝ] E
  skew : ∀ x y, inner ℝ (R x) y = -inner ℝ x (R y)
  symm : ∀ x y, inner ℝ (C x) y = inner ℝ x (C y)
  positive : ∀ x, 0 ≤ inner ℝ x (C x)
  defect : ∀ x, C (C x) = x + R (R x)
  commute : ∀ x, C (R x) = R (C x)

namespace Polar
variable (P : Polar E)

theorem back (x : E) : (P.C+P.R) ((P.C-P.R) x) = x := by
  simp only [LinearMap.add_apply,LinearMap.sub_apply,map_sub,P.defect,P.commute]
  abel

theorem forth (x : E) : (P.C-P.R) ((P.C+P.R) x) = x := by
  simp only [LinearMap.add_apply,LinearMap.sub_apply,map_add,P.defect,P.commute]
  abel

theorem pair (x y : E) : inner ℝ ((P.C-P.R) x) y = inner ℝ x ((P.C+P.R) y) := by
  rw [LinearMap.sub_apply,LinearMap.add_apply,inner_sub_left,inner_add_right,P.symm,P.skew,
    sub_neg_eq_add]

def phase : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := ⟨P.C-P.R,P.C+P.R,P.back,P.forth⟩
  norm_map' x := by
    change ‖(P.C-P.R) x‖ = ‖x‖
    have h := P.pair x ((P.C-P.R) x)
    rw [P.back,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg ((P.C-P.R) x),norm_nonneg x]

def U : E ≃ₗᵢ[ℝ] E :=
  (P.phase.trans P.phase).trans (LinearIsometryEquiv.neg ℝ)

theorem operator (x : E) : P.U x = -P.phase (P.phase x) := rfl

theorem rotate (x : E) : P.phase (P.R x) + P.phase (P.R x) = x + P.U x := by
  rw [P.operator]
  have h : P.phase (P.phase x) + P.phase (P.R x) + P.phase (P.R x) = x := by
    rw [← map_add,← map_add]
    change (P.C-P.R) (P.C x-P.R x+P.R x+P.R x) = x
    rw [sub_add_cancel]
    exact P.forth x
  rw [← sub_eq_iff_eq_add'.mpr (show
      x = P.phase (P.phase x) + (P.phase (P.R x) + P.phase (P.R x))
      by rw [← add_assoc,h])]
  abel

def probe (a b : E) (n : ℤ) := inner ℝ b (P.R (tick P.U n a))
def tune (b : E) := P.U (P.phase b)

theorem translated (x : E) (n : ℤ) :
    tick P.U (n+1) x = P.U (tick P.U n x) := by
  rw [add_comm,join,tick,zpow_one]

theorem reading (a b : E) (n : ℤ) :
    2*P.probe a b n = inner ℝ (P.tune b) (tick P.U (n+1) a) +
      inner ℝ (P.tune b) (tick P.U (n+1+1) a) := by
  rw [probe,← P.phase.inner_map_map,two_mul,← inner_add_right,P.rotate,inner_add_right,
    tune,P.translated a (n+1),P.U.inner_map_map,P.translated,P.U.inner_map_map]

end Polar
end ClockFlow.Arrow
