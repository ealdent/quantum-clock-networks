import Formal.ClockFullPeriodMissing

/-!
The exact schedule criterion for periodic orbits first revealed by the full period. Surjectivity means that every residue class occurs at least once.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FullPeriod
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {f g : ℕ → X → ℂ} {U : Mat X} {v : X → ℂ}
variable {d n i j l m : ℕ} {z : ℂ}
variable {k : Fin (d+1)}

theorem covers (u : Orbit f) (v : Orbit g) (p : Period f d) (q : Period g d)
    (h : Window f g (d+1)) (a : Y → ℕ) (r : Function.Surjective (residue d ∘ a)) :
    Beats (f ∘ a) (g ∘ a) := by
  rw [criterion (f:=f ∘ a) (g:=g ∘ a) (fun i => u.normal (a i)) (fun i => v.normal (a i))]
  rintro ⟨V,k,w⟩
  apply RayFrame.excludes (f:=sectionOf f (d+1)) (g:=sectionOf g (d+1)) _ h
  refine ⟨V,k,?_⟩
  intro i
  obtain ⟨j,l⟩ := r i
  subst i
  change changeBasis V (ray (f (a j % (d+1)))) = ray (g (a j % (d+1)))
  rw [← p,← q]
  exact w j

theorem schedule (u : Orbit f) (v : Orbit g) (p : Period f d) (q : Period g d)
    (s : ¬ Window f g d) (h : Window f g (d+1)) (a : Y → ℕ) :
    Beats (f ∘ a) (g ∘ a) ↔ Function.Surjective (residue d ∘ a) :=
  ⟨fun w => Classical.byContradiction fun t => RayFrame.excludes (missing u v p q s a t) w,
    covers u v p q h a⟩

theorem short (u : Orbit f) (v : Orbit g) (p : Period f d) (q : Period g d)
    (s : ¬ Window f g d) (a : Y → ℕ) (l : Fintype.card Y ≤ d) (M : Operator (Y → X)) :
    ∃ U, BasisChange U ∧ RayFrame.chance M (f ∘ a) (g ∘ a) U ≤ 1/2 := by
  apply RayFrame.blocked
  apply missing u v p q s
  intro t
  have e := Fintype.card_le_of_surjective _ t
  rw [Fintype.card_fin] at e
  omega

end ClockNetwork.FullPeriod
