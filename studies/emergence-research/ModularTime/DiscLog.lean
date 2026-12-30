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
namespace ModularTime.Comparison.Noise

def disc := Metric.closedBall (0:ℂ) 1
theorem member {w : ℂ} : w ∈ disc ↔ ‖w‖ ≤ 1 := by
  simp [disc,Metric.mem_closedBall]
theorem compact_disc : IsCompact disc := isCompact_closedBall _ _
theorem center_mem : (0:ℂ) ∈ disc := by simp [member]

def radial (n j : ℕ) (z : ℂ) := ((j:ℝ)/n) • z

theorem segment {n j : ℕ} (g : j ≤ n) (k : 0 < n) : MapsTo (radial n j) disc disc := by
  intro z a
  rw [member,radial,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (member.mp a)).trans
    ((div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast g))

theorem next {n j : ℕ} (k : 0 < n) {z : ℂ} (a : z ∈ disc) :
    dist (radial n (j+1) z) (radial n j z) ≤ 1/(n:ℝ) := by
  rw [dist_eq_norm,radial,radial,← sub_smul,norm_smul,Nat.cast_succ,
    ← sub_div,add_sub_cancel_left,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (member.mp a)

theorem quotient {x y : ℂ} (h : dist x y < ‖y‖) : x/y ∈ Complex.slitPlane := by
  have e := lt_of_le_of_lt dist_nonneg h
  have n : y ≠ 0 := norm_pos_iff.mp e
  have t : ‖1-x/y‖ < 1 := by
    rw [← div_self n,div_sub_div_same,norm_div,div_lt_one e,← dist_eq_norm,dist_comm]
    exact h
  apply Complex.mem_slitPlane_iff.mpr
  left
  have w := (Complex.re_le_norm _).trans_lt t
  rw [Complex.sub_re,Complex.one_re] at w
  linarith

variable {f : ℂ → ℂ}

theorem fine (c : ContinuousOn f disc) (h : ∀ z ∈ disc, f z ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ j < n, ∀ z ∈ disc,
      f (radial n (j+1) z)/f (radial n j z) ∈ Complex.slitPlane := by
  obtain ⟨x,a,m⟩ := compact_disc.exists_isMinOn (Set.nonempty_of_mem center_mem) c.norm
  obtain ⟨d,p,r⟩ := Metric.uniformContinuousOn_iff.mp
    (compact_disc.uniformContinuousOn_of_continuous c) _ (norm_pos_iff.mpr (h x a))
  obtain ⟨n,k⟩ := exists_nat_one_div_lt p
  refine ⟨n+1,by omega,?_⟩
  intro j g z w
  have u := segment g.le (by omega) w
  refine quotient (lt_of_lt_of_le (r _ (segment g (by omega) w) _ u ?_) (m u))
  exact (next (j := j) (by omega) w).trans_lt (by simpa using k)

end ModularTime.Comparison.Noise
end
