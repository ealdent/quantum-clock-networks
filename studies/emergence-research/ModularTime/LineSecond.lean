import ModularTime.LineChange

noncomputable section
namespace ModularTime.HiddenLine
open Set Real Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Test
variable (U : H ≃ₗᵢ[ℝ] H) (u : Function.Involutive U) (P : Test H)

include u

theorem angle (x y : H) : let B := change U P
    2*⟪x,P.op y-B.op y⟫_ℝ = 2*⟪x-U x,B.op (y-U y)⟫_ℝ -
      ⟪x-U x,B.op y-U (B.op y)⟫_ℝ - ⟪y-U y,B.op x-U (B.op x)⟫_ℝ := by
  dsimp only
  rw [twiceDiff U u,twiceDiff U u,map_sub,inner_sub_right,inner_sub_right]
  rw [show ⟪y-U y,(change U P).op x⟫_ℝ = ⟪x,(change U P).op (y-U y)⟫_ℝ by
    rw [real_inner_comm,(change U P).sym]]
  simp only [inner_sub_left,inner_sub_right,map_sub,toChange U u P,
    show ∀ z, U (U z)=z from u,U.inner_map_map]
  ring

theorem second {ε : ℝ} (x y : H) (a : ‖x-U x‖ ≤ ε*‖x‖) (b : ‖y-U y‖ ≤ ε*‖y‖)
    (e : ‖(change U P).op x-U ((change U P).op x)‖ ≤ ε*‖x‖)
    (f : ‖(change U P).op y-U ((change U P).op y)‖ ≤ ε*‖y‖) :
    |⟪x,P.op y-(change U P).op y⟫_ℝ| ≤ 2 * ε^2 * ‖x‖ * ‖y‖ := by
  have q := angle U u P x y
  dsimp only at q
  have t := (abs_real_inner_le_norm _ _).trans (mul_le_mul a
    (((change U P).contracts _).trans b) (norm_nonneg _) ((norm_nonneg _).trans a))
  have m := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul a f (norm_nonneg _) ((norm_nonneg _).trans a))
  have n := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul b e (norm_nonneg _) ((norm_nonneg _).trans b))
  rw [abs_le] at t m n ⊢
  constructor <;> linarith

theorem close {ε : ℝ} (p : 0 ≤ ε) (S : Set H)
    (stable : ∀ x ∈ S, (change U P).op x ∈ S)
    (rest : ∀ x ∈ S, x-(change U P).op x ∈ S)
    (small : ∀ x ∈ S, ‖x-U x‖ ≤ ε*‖x‖) : Close S ε P (change U P) := by
  refine ⟨stable,rest,fun y s => rotated U u P y (small _ (stable _ s))
    (small _ (rest _ s)) p,?_⟩
  have z : ∀ x ∈ S, ‖(change U P).op x - U ((change U P).op x)‖ ≤ ε*‖x‖ :=
    fun x s => (small _ (stable _ s)).trans (mul_le_mul_of_nonneg_left
      ((change U P).contracts _) p)
  exact fun x s y t => second U u P x y (small x s) (small y t) (z x s) (z y t)

end Test

end ModularTime.HiddenLine

