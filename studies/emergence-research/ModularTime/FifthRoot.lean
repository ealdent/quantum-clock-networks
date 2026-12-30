import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ModularTime.Fifth
open Set Real Filter
open scoped NNReal


abbrev rad : ℝ := 1 / 10^9

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The numeric inputs to the finite arithmetic certificate. The equation is
written in coordinates relative to the proposed rational centre. -/
structure System (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  J : E ≃ₗ[ℝ] E
  B : E →ₗ[ℝ] E →ₗ[ℝ] E
  b : E
  inverse : ∀ x, ‖J.symm x‖ ≤ 104 * ‖x‖
  cost : ∀ x y, ‖B x y‖ ≤ 10 * ‖x‖ * ‖y‖
  residual : ‖b‖ ≤ 2/10^15 + 1/10^12

namespace System
variable (S : System E)

def step (x : E) := -(S.J.symm (S.b + S.B x x))

theorem stay (x : E) (h : ‖x‖ ≤ rad) : ‖S.step x‖ ≤ rad := by
  have b := mul_le_mul_of_nonneg_left (norm_add_le S.b (S.B x x)) (by norm_num : (0:ℝ) ≤ 104)
  rw [step,norm_neg]
  refine ((S.inverse _).trans b).trans ?_
  have c := mul_le_mul_of_nonneg_left (mul_self_le_mul_self (norm_nonneg x) h)
    (by norm_num : (0:ℝ) ≤ 10)
  unfold rad at *
  linarith [S.residual,S.cost x x]

theorem lip (x y : E) (a : ‖x‖ ≤ rad) (b : ‖y‖ ≤ rad) :
    ‖S.step x - S.step y‖ ≤ (1/2)*‖x-y‖ := by
  have e : S.B x x - S.B y y = S.B (x-y) x + S.B y (x-y) := by
    rw [map_sub,LinearMap.sub_apply,map_sub]
    abel
  rw [step,step,neg_sub_neg,norm_sub_rev,← map_sub,add_sub_add_left_eq_sub,e]
  refine (S.inverse _).trans ?_
  have d := norm_nonneg (x-y)
  have l := mul_le_mul_of_nonneg_left a d
  have r := mul_le_mul_of_nonneg_right b d
  unfold rad at l r
  linarith [S.cost (x-y) x,S.cost y (x-y),norm_add_le (S.B (x-y) x) (S.B y (x-y))]

theorem root [CompleteSpace E] :
    ∃! x : E, ‖x‖ ≤ rad ∧ S.b + S.J x + S.B x x = 0 := by
  let D := Metric.closedBall (0:E) rad
  have mem (x : E) : x ∈ D ↔ ‖x‖ ≤ rad := by simp [D]
  have inside : MapsTo S.step D D := fun x h => (mem _).mpr (S.stay x ((mem _).mp h))
  let half : ℝ≥0 := ⟨1/2,by norm_num⟩
  have C : ContractingWith half (inside.restrict S.step D D) := by
    refine ⟨show half < 1 by rw [← NNReal.coe_lt_coe]; norm_num [half],?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (S.step x.val) (S.step y.val) ≤ (1/2:ℝ)*dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    exact S.lip _ _ ((mem _).mp x.property) ((mem _).mp y.property)
  obtain ⟨x,m,w,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete inside C ((mem 0).mpr (by norm_num [rad])) (edist_ne_top _ _)
  have u : S.step x = x := w
  have k := congrArg S.J u
  rw [step,map_neg,LinearEquiv.apply_symm_apply] at k
  refine ⟨x,⟨(mem _).mp m,by rw [← k]; abel⟩,?_⟩
  rintro y ⟨e,t⟩
  have v : S.step y = y := by
    apply S.J.injective
    rw [step,map_neg,LinearEquiv.apply_symm_apply]
    rw [add_right_comm,add_eq_zero_iff_neg_eq] at t
    exact t
  have g := S.lip y x e ((mem _).mp m)
  rw [u,v] at g
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

end System

/-- Missing entries of the Gram deficit solve a homogeneous equation. -/
theorem completion (T U : E →ₗ[ℝ] E) (lower : ∀ x, ‖x‖ ≤ 16*‖T x‖)
    (shift : ∀ x, ‖T x-U x‖ ≤ 20*rad*‖x‖) (x : E) (h : U x = 0) : x = 0 := by
  have b := shift x
  rw [h,sub_zero,rad] at b
  exact norm_eq_zero.mp (by linarith [lower x,norm_nonneg x])

end ModularTime.Fifth

