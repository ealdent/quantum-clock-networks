import Formal.ClockLastWindowResult

/-!
The lower bound is a span obstruction. All dates in any translated shorter window can be aligned at once. Selecting, reordering or repeating them cannot yield a uniform advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastWindow
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)

theorem align_prefix (u : Orbit f) (v : Orbit g) (a : ¬Window f g m)
    {I : Type} [Fintype I] (j : I → ℕ) (h : ∀ i, j i < m) (l : ℕ) :
    RayFrame.Same (fun i => f (l+j i)) (fun i => g (l+j i)) := by
  obtain ⟨c,w,r⟩ := (phase_match u v).mp a
  apply RayFrame.align (c:=c ∘ j)
  refine ⟨fun i => w _,fun i k => ?_⟩
  rw [u.shift,v.shift]
  exact r _ (h i) _ (h k)

theorem selected (u : Orbit f) (v : Orbit g) (a : Delayed f g t)
    {I : Type} [Fintype I] (j : I → ℕ) (h : ∀ i, j i < 2*t) (l : ℕ)
    (M : Operator (I → X)) :
    ∃ W, BasisChange W ∧
      RayFrame.chance M (fun i => f (l+j i)) (fun i => g (l+j i)) W ≤ 1/2 :=
  RayFrame.blocked (align_prefix u v a.1 j h l) M

theorem response (u : Orbit f) (v : Orbit g) (a : Delayed f g t)
    (D : (Fin (2*t) → Mat X) → ℝ) (s : Continuous D) :
    ∃ W, BasisChange W ∧
      RayFrame.rate D (sectionOf f (2*t)) (sectionOf g (2*t)) W ≤ 1/2 := by
  apply RayFrame.obstruction _ s
  exact not_not.mp (fun d => a.1 ((RayFrame.criterion (cut u _) (cut v _)).mpr d))

theorem no_information (h : BasisChange U) (e : dot x x = 1)
    (p : ∀ m, Direction U x m ↔ 2*t+1 ≤ m)
    {I : Type} [Fintype I] (j : I → ℕ) (k : ∀ i, j i < 2*t) (M : Operator (I → X)) :
    ∃ W, BasisChange W ∧ RayFrame.chance M ((SignWindow.run U x) ∘ j)
      ((SignWindow.run Uᴴ x) ∘ j) W ≤ 1/2 := by
  have r := (cutoff (SignWindow.clock h e) (opposite h e)).mpr p
  simpa only [zero_add,Function.comp_def] using
    selected (SignWindow.clock h e) (opposite h e) r j k 0 M

end ClockNetwork.LastWindow
