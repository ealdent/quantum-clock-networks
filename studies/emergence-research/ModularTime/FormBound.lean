import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Evolution
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An upper bound on the form in terms of two squared input costs. -/
def controls (S : Set H) (D : H →L[ℂ] H) (q : H → ℝ) (a : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, 2 * ‖⟪x, D y⟫_ℂ‖ ≤ a * (q x + q y)

variable {S : Set H} {D E : H →L[ℂ] H} {q r : H → ℝ} {a b c : ℝ}

/-- The best constant on a bounded spectral band cannot permit strict improvement. -/
theorem bootstrap (q0 : ∀ x ∈ S, 0 ≤ q x) (init : controls S D q a)
    (step : ∀ u : ℝ, c < u → controls S D q u → ∃ v < u, controls S D q v) :
    controls S D q c := by
  let A := {t : ℝ | c ≤ t ∧ controls S D q t}
  have z : IsClosed A := by
    change IsClosed (Ici c ∩ {t : ℝ | controls S D q t})
    apply isClosed_Ici.inter
    unfold controls
    simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.mul continuous_const)
  have n : A.Nonempty := by
    refine ⟨max c a, le_max_left _ _, fun x hx y hy => ?_⟩
    exact (init x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (add_nonneg (q0 x hx) (q0 y hy)))
  have f : BddBelow A := ⟨c, fun _ t => t.1⟩
  have j : c ≤ sInf A ∧ controls S D q (sInf A) := z.csInf_mem n f
  rcases j.1.eq_or_lt with eq|lt
  · rw [eq]
    exact j.2
  obtain ⟨v, l, h⟩ := step _ lt j.2
  have z' : max c v ∈ A := by
    refine ⟨le_max_left _ _, fun x hx y hy => ?_⟩
    exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (add_nonneg (q0 x hx) (q0 y hy)))
  exact absurd (csInf_le f z') (not_le.mpr (max_lt lt l))

theorem crude_pair (h : ∀ y, ‖D y‖ ≤ a * ‖y‖) (a0 : 0 ≤ a) (x y : H) :
    2 * ‖⟪x, D y⟫_ℂ‖ ≤ a * (‖x‖^2 + ‖y‖^2) := by
  have l := (norm_inner_le_norm (𝕜 := ℂ) x (D y)).trans
    (mul_le_mul_of_nonneg_left (h y) (norm_nonneg x))
  linarith [mul_nonneg a0 (sq_nonneg (‖x‖ - ‖y‖))]

theorem crude (a0 : 0 ≤ a) (h : ∀ y, ‖D y‖ ≤ a * ‖y‖)
    (q0 : ∀ x ∈ S, ‖x‖^2 ≤ q x) : controls S D q a := by
  intro x hx y hy
  exact (crude_pair h a0 x y).trans
    (mul_le_mul_of_nonneg_left (add_le_add (q0 x hx) (q0 y hy)) a0)

theorem controls.plus (d : controls S D q a) (e : controls S E q b) :
    controls S (D+E) q (a+b) := by
  intro x hx y hy
  rw [ContinuousLinearMap.add_apply,inner_add_right]
  linarith [d x hx y hy,e x hx y hy,norm_add_le ⟪x,D y⟫_ℂ ⟪x,E y⟫_ℂ]

theorem controls.minus (d : controls S D q a) (e : controls S E q b) :
    controls S (D-E) q (a+b) := by
  intro x hx y hy
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]
  linarith [d x hx y hy,e x hx y hy,norm_sub_le ⟪x,D y⟫_ℂ ⟪x,E y⟫_ℂ]

end ModularTime.Comparison.Evolution
end
