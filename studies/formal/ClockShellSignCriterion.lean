import Formal.ClockShellSignStates

/-!
Two real calendars of independent preparations. A single conserved test works for every common origin and frame exactly when the logical vector lists differ on a permutation product.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ShellSign
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open FrameShell (Iso Shell)
open UnitaryClock (Model embed drive)
open scoped ComplexConjugate Matrix
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
variable {U V : Mat X} {x : X → ℂ} {E : Matrix Y X ℂ} {L : Y → ℝ} {r : ℝ}
variable {f g : I → X → ℂ} {p : Equiv.Perm I} {d m : ℕ}
variable {M : Operator (I → Y)} {W : Mat Y} {H : Y → ℝ}
open UnitaryClock (localLaw total)
variable {C : Model U} {a b : I → ℝ}

theorem detectable (C : Model U) (e : dot x x = 1) (a b : I → ℝ) :
    Detectable C x a b ↔ Beats (list C x a) (list C x b) := by
  rw [← exact_test (UnitaryClock.encoded C) (UnitaryClock.shell C) (prepared C e a)
    (prepared C e b) (localLaw C)]
  simp only [Detectable,Wins,actual]

theorem products (C : Model U) (e : dot x x = 1) (a b : I → ℝ) :
    Detectable C x a b ↔
      ∃ p, loopValue p (list C x a) ≠ loopValue p (list C x b) := by
  exact (detectable C e a b).trans (RayFrame.exact_test (prepared C e a) (prepared C e b))

theorem obstruction (e : dot x x = 1) (h : ¬Detectable C x a b) (t : ℝ)
    (M : Operator (I → X × X)) :
    ∃ W, Allowed (total C) W ∧ outcome C x a b M t W ≤ 1/2 := by
  rw [detectable C e,criterion (prepared C e a) (prepared C e b),not_not] at h
  obtain ⟨W,k,r⟩ := always (UnitaryClock.encoded C) (UnitaryClock.shell C) h (localLaw C) t M
  exact ⟨W,k,by rw [actual];exact r⟩

theorem advantage (e : dot x x = 1)
    (h : loopValue p (list C x a) ≠ loopValue p (list C x b)) :
    ∃ M, Fits M ∧ ∀ t W, BasisChange W → outcome C x a b M t W =
      1/2 + ‖loopValue p (list C x a) - loopValue p (list C x b)‖ / 4 := by
  have r := UnitaryClock.encoded C
  obtain ⟨M,k,w⟩ := RayFrame.advantage (p:=p) (normal r (prepared C e a))
    (normal r (prepared C e b)) (by rwa [loop r,loop r])
  simp only [loop r] at w
  refine ⟨M,k,fun t W u => ?_⟩
  rw [actual,score]
  exact w _ (UnitaryAverage.compose u (UnitaryClock.shift _ _))

end ClockNetwork.ShellSign
