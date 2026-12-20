import Formal.ClockOddTrialUniform
import Formal.ClockOddFlipPool

/-!
A whole calendar of stationary pair states, as a function of the signed delay. Every fixed delay depends continuously on the preparation.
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

abbrev Family (X : Type) := ℝ → Mat (X × X)

def path (C : Model U) (x : X → ℂ) (a : ℝ) (W : Mat (X × X)) (s : ℝ) :=
  changeBasis W (source C (ray x) (a+s))

def reverse (v : Family X) (s : ℝ) := v (-s)

omit [Fintype X] in
theorem reversed (v : Family X) : reverse (reverse v) = v := by
  funext s
  simp [reverse]

omit [Fintype X] in
theorem back : Continuous (reverse (X:=X)) :=
  continuous_pi fun s => continuous_apply (-s)

theorem record (C : Model U) (a : ℝ) (W : Mat (X × X)) :
    Continuous (fun x => path C x a W) := by
  have r : Continuous (fun x : X → ℂ => ray x) :=
    continuous_matrix fun i j => (continuous_apply i).mul (continuous_apply j).star
  have v : Continuous (fun x => FrameShell.send (UnitaryClock.embed C) (ray x)) :=
    ((continuous_const (y:=UnitaryClock.embed C)).matrix_mul r).matrix_mul
      (continuous_const (y:=(UnitaryClock.embed C)ᴴ))
  refine continuous_pi fun s => ?_
  simp only [path,source,UnitaryClock.phase_action,changeBasis]
  exact (continuous_const.mul ((continuous_const.mul v).mul continuous_const)).mul continuous_const

theorem align {y : X → ℂ} (h : OddFlip.Opposite C x y) (a b : ℝ) :
    ∃ R, Allowed (total C) R ∧ ∀ W,
      path C x a (W*R) = reverse (path C y b W) := by
  obtain ⟨R,r,z⟩ := OddFlip.origins h a b
  refine ⟨R,r,fun W => ?_⟩
  funext t
  rw [path,OddFlip.compose,z]
  rfl

def observe (d : I → ℝ) (M : Operator (I → X × X)) (v : Family X) :=
  RayFrame.read M (fun i => v (d i))

theorem physical (d : I → ℝ) (M : Operator (I → X × X)) :
    Continuous (observe d M) :=
  (RayFrame.read_continuous M).comp (continuous_pi fun i => continuous_apply (d i))

end ClockNetwork.OddPath
