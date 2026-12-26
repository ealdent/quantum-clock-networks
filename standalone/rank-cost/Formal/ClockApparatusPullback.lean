import Formal.ClockApparatusCompression

/-!
Every energy-intertwining isometry followed by an
invariant binary test yields an invariant effect on the
input. This includes commuting unitaries and pointers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Offset
variable (V : Offset.Map X Y) (T : Operator Y)

def pullback : Operator X := (back V).comp (T.comp V)

theorem pull_form (u v : X → ℂ) : dot u (pullback V T v) = dot (V u) (T (V v)) :=
  pairing ..

theorem pulled_effect (v : ∀ u, weight (V u) = weight u) (h : Effect T) :
    Effect (pullback V T) := by
  constructor
  · intro u w
    rw [pull_form,← dual w (pullback V T u),pull_form,dual,h.herm]
  · intro u
    rw [mean,pull_form]
    exact h.lower _
  intro u
  rw [mean,pull_form,← v u]
  exact h.upper _

theorem pulled_commutes (H : Operator X) (K : Operator Y)
    (s : SymmetricOp H) (t : SymmetricOp K) (v : ∀ u, V (H u) = K (V u))
    (c : Commute K T) : Commute H (pullback V T) := by
  apply LinearMap.ext
  intro u
  apply equal
  intro w
  rw [Module.End.mul_apply,Module.End.mul_apply,s w,pull_form,pull_form,v,v,← t,
    commute_apply _ _ c]

variable {Z : Type} [Fintype Z] (r : Reference Z) (H M : Operator X)
theorem implemented (V : Offset.Map (X × Z) Y) (K : Operator Y)
    (s : SymmetricOp H) (t : SymmetricOp K)
    (v : ∀ u, weight (V u) = weight u)
    (e : ∀ u, V (Witness.joined H r.law u) = K (V u))
    (h : Effect T) (c : Commute K T)
    (w : ∀ u, mean T (V (product u r.state)) = mean M u) :
    r.realizes H M := by
  refine ⟨pullback V T,pulled_effect V T v h,
    pulled_commutes V T _ K (Witness.joined_sym _ _ s r.herm) t e c,?_⟩
  intro u
  rw [mean,pull_form]
  exact w u

end ClockNetwork.Apparatus
