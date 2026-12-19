import Formal.ClockUniversalEqual

/-!
Any simultaneous replacement equates responses along
each supported row and column separately. The two
terms cannot cancel on a one-coordinate change.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y)) (t : Sharp L T)
variable (φ ψ : Source d) (h : weight φ = 1) (k : weight ψ = 1)
variable (e : Effect T) (c : Commute (jointLaw L φ ψ) T)
def respects (i : Bool) (v : Source d) (Q : Choice d → Operator Y) : Prop :=
  ∀ x z, v x ≠ 0 → v z ≠ 0 → ∀ y, Q (arrange i x y) = Q (arrange i z y)

include d2 t h k e c
theorem along_rows : respects true φ (response L T) := by
  intro x z a b y
  by_cases g : x=z
  · rw [g]
  apply linked d2 L T t φ ψ h k _ _ (different_choice true x y z g) e c
  simp [arrange,link,dialAt,g,a,b]

theorem along_columns : respects false ψ (response L T) := by
  intro x z a b y
  by_cases g : x=z
  · rw [g]
  apply linked d2 L T t φ ψ h k _ _ (different_choice false x y z g) e c
  simp [arrange,link,dialAt,g,a,b]

def full (v : Source d) : Prop := ∀ x, v x ≠ 0
omit d2 t h k e c in
theorem flat_full : full (Offset.flat d) := by
  intro x
  have w : Complex.normSq (Offset.flat d x) = 1/d := amp_unit
  intro u
  rw [u,map_zero] at w
  exact one_div_ne_zero (by exact_mod_cast NeZero.ne d) w.symm

theorem one_extra (u : full φ) (v : full ψ) (p : Choice d) :
    response L T p = response L T (0,0) := by
  rcases p with ⟨x,y⟩
  exact (along_rows d2 L T t φ ψ h k e c x 0 (u _) (u _) y).trans
    (along_columns d2 L T t φ ψ h k e c y 0 (v _) (v _) 0)

end ClockNetwork.Universal
