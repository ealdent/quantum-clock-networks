import Formal.ClockOddPathGap
import Formal.ClockOddPathTable

/-!
Access to arbitrary continuous functions of the entire trajectory cannot change which families admit a common success margin. Two conserved measurements on independent triples suffice.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddPath
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open Filter Topology
open scoped Matrix ComplexConjugate
open UnitaryClock (Model)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {f : A → X → ℂ}
variable {t δ : ℝ}
open OddTrial (limits Robust Uniform response)
open CycleProbe (changeBasis)
open ShellSign (Allowed)
open UnitaryClock (total source)
variable {W : Mat (X × X)} {u : ℝ} {I : Type} [Fintype I]

theorem sufficient (e : Normal f) (h : Robust C f) : Contrast C f := by
  obtain ⟨k,F,u,b,w,g⟩ := (OddTrial.classification C e).mpr h
  refine ⟨fun v => F (table v) true,2*u-1,
    (w.continuous true).comp settings,by linarith,fun i a W r => ?_⟩
  have d : u ≤ F (response C f (i,true)) true := g (i,true)
  have z : u ≤ F (response C f (i,false)) false := g (i,false)
  have h := w.conflict (OddTrial.valid C e (i,false)) Bool.false_ne_true
  simp only [gap,direct e _ _ r,backward e _ _ r]
  linarith

theorem criterion (C : Model U) (e : Normal f) : Contrast C f ↔ Robust C f :=
  ⟨necessary,sufficient e⟩

theorem replace (C : Model U) (e : Normal f) {r : Set ℝ}
    (p : ∃ᶠ t in 𝓝[>] (0:ℝ), t ∈ r) :
    Contrast C f ↔ ∃ s : Finset (Bool × ℝ), (∀ x ∈ s, x.2 ∈ r) ∧
      ClockTrials.Reliable (response C f) Prod.snd (OddTrial.schedule s) :=
  (criterion C e).trans (OddTrial.schedule_iff C e p)

theorem obstruct (h : ¬Robust C f) (d : I → ℝ) (M : Operator (I → X × X))
    (b : 1/2 < u) : ∃ i a W, Allowed (total C) W ∧
      ShellSign.outcome C (f i) d (-d) M a W < u := by
  by_contra! w
  exact h (arbitrary d M b w)

end ClockNetwork.OddPath
