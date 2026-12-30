import ModularTime.OneExtra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real

def slack (x : ℝ) := x+sin x-π/2*(1-cos x)
def sign (x : ℝ) := 2*cos (x/2)-π*sin (x/2)

variable {x y : ℝ}

theorem sign_order (l : 0 ≤ x) (h : x ≤ y) (u : y ≤ π) : sign y ≤ sign x := by
  have a := cos_le_cos_of_nonneg_of_le_pi (x := x/2) (y := y/2)
    (by linarith) (by linarith [pi_pos]) (by linarith)
  have b := sin_le_sin_of_le_of_le_pi_div_two (x := x/2) (y := y/2)
    (by linarith [pi_pos]) (by linarith) (by linarith)
  unfold sign
  linarith [mul_le_mul_of_nonneg_left b pi_pos.le]

theorem slope (x : ℝ) : HasDerivAt slack (cos (x/2)*sign x) x := by
  have a := ((hasDerivAt_id' x).add (hasDerivAt_sin x)).sub
    (((hasDerivAt_cos x).const_sub (1:ℝ)).const_mul (π/2))
  have b := cos_two_mul (x/2)
  have c := sin_two_mul (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at b c
  unfold slack sign
  convert a using 1
  rw [b,c]
  ring

theorem half (l : 0 ≤ x) (u : x ≤ π) : 0 ≤ cos (x/2) :=
  cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩

theorem first_arc (l : 0 ≤ x) (u : x ≤ π) : 0 ≤ slack x := by
  have d : Differentiable ℝ slack := fun t => (slope t).differentiableAt
  rcases le_total 0 (sign x) with h|h
  · have r : MonotoneOn slack (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) d.continuous.continuousOn d.differentiableOn
      intro t a
      obtain ⟨i,j⟩ := (interior_subset a : t ∈ Set.Icc 0 x)
      rw [(slope t).deriv]
      exact mul_nonneg (half i (j.trans u)) (h.trans (sign_order i j u))
    have g := r (Set.left_mem_Icc.mpr l) (Set.right_mem_Icc.mpr l) l
    rwa [show slack 0 = 0 by simp [slack]] at g
  have r : AntitoneOn slack (Set.Icc x π) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) d.continuous.continuousOn d.differentiableOn
    intro t a
    obtain ⟨i,j⟩ := (interior_subset a : t ∈ Set.Icc x π)
    rw [(slope t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (half (l.trans i) j) ((sign_order l i j).trans h)
  have g := r (Set.left_mem_Icc.mpr u) (Set.right_mem_Icc.mpr u) u
  rwa [show slack π = 0 by simp [slack];ring] at g

/-- The scalar Margolus–Levitin inequality. -/
theorem margolus (l : 0 ≤ x) : π/2*(1-cos x)-sin x ≤ x := by
  rcases le_total x π with u|u
  · linarith [show 0 ≤ x+sin x-π/2*(1-cos x) from first_arc l u]
  have a := sin_le (sub_nonneg.mpr u)
  rw [sin_sub_pi] at a
  linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos x) pi_pos.le]

end Bandwidth

end ModularTime.Krylov
end
