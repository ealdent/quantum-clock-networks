import Formal.ClockOddTrialSource
import Formal.ClockOddTrialMargin

/-!
For a finite catalogue, the two fixed settings at each sufficiently short lag are enough precisely when no reverse response can hide among the forward sources.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddTrial
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open Filter Topology
open scoped Matrix ComplexConjugate
open UnitaryClock (Model)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {f : A → X → ℂ}
variable {t δ : ℝ}

def step (t : ℝ) (b : Bool) := (b,t)

theorem separates (h : OddProbe.target (OddProbe.value C (f i) t) ≠
    OddProbe.target (OddProbe.value C (f j) (-t))) :
    ∃ b, response C f (i,true) b t ≠ response C f (j,false) b t := by
  by_contra! u
  exact h (funext u)

theorem finite [Fintype A] (C : Model U) (e : Normal f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), NoFlip C f ↔
      ClockTrials.Stable (response C f) Prod.snd (step t) := by
  filter_upwards [OddProbe.catalogue C f e] with t p
  constructor
  · intro h
    letI : TopologicalSpace A := ⊥
    letI : DiscreteTopology A := ⟨rfl⟩
    apply compact (fun _ _ => continuous_of_discreteTopology)
    intro i j
    exact separates (mt (p i j).2.mp (h i j))
  exact fun s => necessary e (ClockTrials.stable (valid C e) s).better

theorem trial [Fintype A] (C : Model U) (e : Normal f) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ClockTrials.Reliable (response C f) Prod.snd (step t) ↔
      NoFlip C f := by
  filter_upwards [finite C e] with t w
  exact ⟨fun s => necessary e s.better,fun h => ClockTrials.stable (valid C e) (w.mp h)⟩

theorem adaptive [Fintype A] (C : Model U) (e : Normal f) :
    ClockTrials.Better (response C f) Prod.snd ↔ NoFlip C f := by
  obtain ⟨_,w⟩ := (trial C e).exists
  exact ⟨necessary e,fun h => (w.mpr h).better⟩

end ClockNetwork.OddTrial
