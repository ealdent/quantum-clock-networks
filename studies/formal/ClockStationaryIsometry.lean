import Formal.ClockStationaryMarginal

/-!
For an isometric encoding V the adjoint is a contraction and a
left inverse. A lifted answer is zero on the orthogonal complement.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Selection
variable (V : Offset.Map X Y) (h : ∀ u, weight (V u) = weight u)

theorem reverse (v : Y → ℂ) (u : X → ℂ) :
    dot (back V v) u = dot v (V u) := by
  rw [← dual,Offset.pairing,dual]

include h
theorem decode (u : X → ℂ) : back V (V u) = u := by
  apply Apparatus.equal
  intro w
  rw [Offset.pairing,mixed_form V h]

theorem contraction (v : Y → ℂ) : weight (back V v) ≤ weight v := by
  have e := Apparatus.re_sq (V (back V v)) v
  rw [← Offset.pairing,dot_self,Complex.ofReal_re,h,sq] at e
  rcases (weight_nn (back V v)).eq_or_lt with m|m
  · rw [← m]; exact weight_nn _
  exact le_of_mul_le_mul_left e m

omit h in
def lift (M : Operator X) : Operator Y := V.comp (M.comp (back V))

omit h in
theorem lifted_form (M : Operator X) (u v : Y → ℂ) :
    dot u (lift V M v) = dot (back V u) (M (back V v)) := (reverse V _ _).symm

theorem lifted_effect {M : Operator X} (m : Effect M) : Effect (lift V M) := by
  constructor
  · intro u v
    rw [lifted_form,← dual v (lift V M u),lifted_form,m.herm,dual]
  · intro u
    rw [mean,lifted_form]
    exact m.lower _
  intro u
  rw [mean,lifted_form]
  exact (m.upper _).trans (contraction V h _)

theorem lifted_answer (M : Operator X) (u : X → ℂ) :
    mean (lift V M) (V u) = mean M u := by
  rw [mean,lifted_form,decode V h,mean]

end ClockNetwork.Stationary
