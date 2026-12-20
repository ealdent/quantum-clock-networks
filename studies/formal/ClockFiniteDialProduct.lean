import Formal.ClockFiniteDialParseval

/-!
One joint measurement pairs a time label with a system answer.
Write the product effects by contracting the marker and pulling a
system measurement back through that contraction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] [Fintype I] {E : I → ℝ} {a : ℝ} (R : Rule E a A) (b : ℝ)
variable {X L : Type} [Fintype X]

open scoped ComplexConjugate
open Stationary Reservoir Selection
namespace Rule
variable (M : L → Operator X)

def outcomes (z : A × L) : Operator (X × I) :=
  (R.prob z.1:ℂ) • pullback (R.slice b z.1) (M z.2)

theorem joint_form (z : A × L) (u v : X × I → ℂ) :
    dot u (R.outcomes b M z v) =
      (R.prob z.1:ℂ) * dot (R.slice b z.1 u) (M z.2 (R.slice b z.1 v)) := by
  rw [outcomes,LinearMap.smul_apply,dot_scale_r,pull_form]

theorem law (k : A) (j : L) (u : X × I → ℂ) :
    mean (R.outcomes b M (k,j)) u = R.prob k * mean (M j) (R.slice b k u) := by
  rw [mean,joint_form,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem povm [Fintype L] (h : POVM M) : POVM (R.outcomes b M) := by
  apply assembled
  · intro z u v
    rw [joint_form,← dual v (R.outcomes b M z u),joint_form,map_mul,Complex.conj_ofReal,dual,
      (h.1 _).herm]
  · rintro ⟨k,j⟩ u
    rw [law]
    exact mul_nonneg (R.positive k).le ((h.1 j).lower _)
  intro u v
  rw [Fintype.sum_prod_type]
  simp only [joint_form,← mul_sum,total_matrix M h,parseval]

end Rule

end ClockNetwork.FiniteDial
