import Formal.ClockRayBasisSharp

/-!
Combine the sharp span and port bounds in a single experiment. The fixed comparison labels can be chosen before the competing orbit is specified.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayBasis
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X]
variable {U V : Mat X} {x y : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {s t r : Finset Y} {i j : Y}
open SignWindow
variable {d : ℕ}

variable {F G : ℕ → X → ℂ}

local instance (priority := 2000) : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a=b)

theorem within (u : Orbit F) (b : Fintype.card X ≤ d) (q : 2 ≤ d) :
    ∃ s : Finset (Fin (2*d-1)), s.card ≤ d ∧
      ∀ G : ℕ → X → ℂ, Orbit G →
      ((∃ m, Window F G m) ↔ ∃ i,
        Beats (take (sectionOf F (2*d-1)) (insert i s))
              (take (sectionOf G (2*d-1)) (insert i s))) := by
  obtain ⟨s,p,e⟩ := universal (cut u (2*d-1))
  exact ⟨s,p.trans ((dimension _ _).trans b),fun G v =>
    (iff_window u v b q).symm.trans (e _ (cut v _))⟩

theorem any_dates (u : Orbit F) (v : Orbit G) (b : Fintype.card X ≤ d) (q : 2 ≤ d)
    [Fintype Y] (a : Y → ℕ) (p : Beats (F ∘ a) (G ∘ a)) :
    ∃ s : Finset (Fin (2*d-1)), s.card ≤ d+1 ∧
      Beats (take (sectionOf F (2*d-1)) s) (take (sectionOf G (2*d-1)) s) := by
  have e := (SignWindow.universal u v b q).mpr
    (fun h => RayFrame.excludes (SignWindow.choice h a) p)
  obtain ⟨s,w,h⟩ := short (cut u _) (cut v _) e
  exact ⟨s,w.trans (Nat.add_le_add_right ((dimension _ _).trans b) _),h⟩

theorem sign (h : BasisChange U) (e : dot x x = 1) (b : Fintype.card X ≤ d) (q : 2 ≤ d) :
    (∃ m, Direction U x m) ↔
      ∃ s : Finset (Fin (2*d-1)), s.card ≤ d+1 ∧ ∃ p : Equiv.Perm s,
        (loopValue p (take (sectionOf (SignWindow.run U x) (2*d-1)) s)).im ≠ 0 := by
  rw [← identify h e b q]
  have u := cut (SignWindow.clock h e) (2*d-1)
  have v := cut (opposite h e) (2*d-1)
  have w (s : Finset (Fin (2*d-1))) :=
    RayFrame.sign (prepared u s) (prepared v s) (fun i j => SignWindow.mirror h e _ _)
  constructor
  · intro r
    obtain ⟨s,p,t⟩ := short u v r
    exact ⟨s,p.trans (Nat.add_le_add_right ((dimension _ _).trans b) _),(w s).mp t⟩
  rintro ⟨s,_,p⟩
  exact (criterion u v).mpr fun r => RayFrame.excludes (restrict r _) ((w s).mpr p)

end ClockNetwork.RayBasis
