import Formal.ClockOddPathRecord

/-!
Every bounded continuous rule on the trajectory must fail to separate a family uniformly if its closure contains a reflected pair. This even holds for an equal-prior average over signs.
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

def gap (D : Family X → ℝ) (v : Family X) := D v - D (reverse v)

def Contrast (C : Model U) (f : A → X → ℂ) :=
  ∃ (D : Family X → ℝ) (u : ℝ), Continuous D ∧ 0 < u ∧
    ∀ i a W, Allowed (total C) W → u ≤ gap D (path C (f i) a W)

variable {D : Family X → ℝ}

theorem pass (c : Continuous D) (a : ℝ) (W : Mat (X × X))
    (l : ∀ i, u ≤ gap D (path C (f i) a W)) (x : limits f) :
    u ≤ gap D (path C x.val a W) := by
  have p := record C a W
  have m : Set.range f ⊆ {x | u ≤ gap D (path C x a W)} := by
    rintro _ ⟨i,rfl⟩
    exact l i
  exact closure_minimal m (isClosed_le continuous_const
    ((c.comp p).sub (c.comp (back.comp p)))) x.property

theorem necessary (p : Contrast C f) : Robust C f := by
  obtain ⟨D,u,c,b,l⟩ := p
  intro x y h
  obtain ⟨R,r,d⟩ := align h 0 0
  let W := UnitaryClock.phases (UnitaryClock.localLaw C) 0
  have w : Allowed (total C) W := ShellSign.phase_allowed _ _ _
  have g := pass c 0 (W*R) (fun i => l i 0 _ (OddFlip.together w r)) x
  have k := pass c 0 W (fun i => l i 0 _ w) y
  rw [d,gap,reversed] at g
  unfold gap at k
  linarith

theorem arbitrary (d : I → ℝ) (M : Operator (I → X × X)) (b : 1/2 < u)
    (l : ∀ i a W, Allowed (total C) W → u ≤ ShellSign.outcome C (f i) d (-d) M a W) :
    Robust C f := by
  apply necessary
  refine ⟨observe d M,2*u-1,physical _ _,by linarith,fun i a W w => ?_⟩
  have h := l i a W w
  change u ≤ (observe d M (path C (f i) a W) + 1 -
    observe d M (reverse (path C (f i) a W))) / 2 at h
  unfold gap
  linarith

end ClockNetwork.OddPath
