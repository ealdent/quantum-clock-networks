import Formal.ClockSignWindowStrip

/-!
A finite complete decision window for any two time-homogeneous pure records. Exact common basis agreement in it propagates to all times.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SignWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {f g : ℕ → X → ℂ}
variable {U V : Mat X} {x : X → ℂ} {c : ℕ → ℂ} {a : ℂ}
variable {n m i j l t d : ℕ}
variable {r : ℕ → ℂ}

theorem no_later (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 0 < t) (k : t ≤ d) (a : d < n) (q : lag f t ≠ 0)
    (e : ∀ l ≤ d, l ≠ t → lag f l ≠ 0 → t+l ≤ n)
    (h : ¬ Window f g n) : RayFrame.Same f g := by
  obtain ⟨c,z⟩ := (phase_match u v).mp h
  obtain ⟨_,w⟩ := complete u v z p k a q e
  exact forever u v b w

theorem adverse (h : RayFrame.Same f g) (n : ℕ) : ¬ Window f g n :=
  excludes (choice h (fun j : Fin n => j.val))

theorem active (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 0 < t) (k : t ≤ d) (q : lag f t ≠ 0) :
    Window f g (d+t) ↔ ¬RayFrame.Same f g := by
  constructor
  · exact fun a h => adverse h _ a
  intro a
  by_contra y
  exact a (no_later u v b p k (by omega) q (by intros;omega) y)

theorem adjacent (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 0 < d) (q : lag f 1 ≠ 0) :
    Window f g (d+1) ↔ ¬RayFrame.Same f g :=
  active u v b one_pos p q

theorem universal (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 2 ≤ d) : Window f g (2*d-1) ↔ ¬RayFrame.Same f g := by
  constructor
  · exact fun a h => adverse h _ a
  intro a
  by_contra h
  obtain ⟨t,r,k,q,_⟩ := first u b
  exact a (no_later u v b r k (by omega) q (by intros;omega) h)

theorem arbitrary (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 2 ≤ d) (h : ¬ Window f g (2*d-1)) {I : Type} [Fintype I]
    (k : I → ℕ) (M : Operator (I → X)) :
    ∃ U, BasisChange U ∧ RayFrame.chance M (f ∘ k) (g ∘ k) U ≤ 1/2 := by
  rw [universal u v b p,not_not] at h
  exact never h k M

theorem iff_window (u : Orbit f) (v : Orbit g) (b : Fintype.card X ≤ d)
    (p : 2 ≤ d) :
    Window f g (2*d-1) ↔ ∃ n, Window f g n := by
  refine ⟨fun t => ⟨_,t⟩,?_⟩
  rintro ⟨n,w⟩
  exact (universal u v b p).mpr fun z => adverse z n w

end ClockNetwork.SignWindow
