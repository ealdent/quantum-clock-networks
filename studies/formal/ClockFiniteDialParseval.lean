import Formal.ClockFiniteDialMeasurement

/-!
The time-label probabilities obtained by contracting one half of a
joint vector add to its squared norm. This includes entangled inputs,
without restricting to stationary states or to the code.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {I A : Type} [Fintype A] [Fintype I] {E : I → ℝ} {a : ℝ} (R : Rule E a A) (b : ℝ)
variable {X L : Type} [Fintype X] [Fintype L]

open scoped ComplexConjugate
open Stationary Reservoir Selection

namespace Rule

theorem form (k : A) (u v : I → ℂ) :
    dot u (R.read b k v) = (R.prob k:ℂ) *
      (conj (dot (R.vector b k) u) * dot (R.vector b k) v) := by
  rw [read,LinearMap.smul_apply,outer_apply,dot_scale_r,dot_scale_r,dual,mul_comm (dot _ v)]

def slice (k : A) := condition (X:=X) (R.vector b k)

theorem parseval (u v : X × I → ℂ) :
    ∑ k, (R.prob k:ℂ) * dot (R.slice b k u) (R.slice b k v) = dot u v := by
  have f (k : A) :
      (R.prob k:ℂ) * dot (R.slice b k u) (R.slice b k v) =
      ∑ x, dot (fun i => u (x,i)) (R.read b k (fun i => v (x,i))) := by
    simp only [form]
    conv_lhs => rw [dot,mul_sum]
    rfl
  simp only [f]
  rw [sum_comm]
  simp only [total_matrix _ (R.measurement b)]
  rw [dot,Fintype.sum_prod_type]
  rfl

theorem probabilities (u : X × I → ℂ) :
    ∑ k, R.prob k * weight (R.slice b k u) = weight u := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,← dot_self,parseval]

end Rule

end ClockNetwork.FiniteDial
