import Formal.ClockOddFlipPool

/-!
The exact three-date minimax value with a hidden reflected alternative. The optimal test for the more likely source attains the value simultaneously at every pair of origins and every common frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddFlip
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed)
open UnitaryClock (Model embed drive)
open ToneRead (spin)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X I : Type} [Fintype X] [Fintype I] {J : Type}
variable {f g : J → X → ℂ} {c : J → ℂ}
variable {U V : Mat X} {C : Model U} {x y : X → ℂ} {s t b : ℝ}
variable {p q F G : X → ℝ} {d : I → ℝ}
variable {W R : Mat (X × X)} {M₀ : Operator (I → X × X)}
variable {a u v : ℝ}

local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

def Optimal (C : Model U) (x y : X → ℂ) (p : ℝ) (d : I → ℝ) (v : ℝ) :=
  (∃ M, Storage.Sharp M ∧ Fits M ∧ ∀ a b W, BasisChange W →
    mixture C x y p d M a b W = v) ∧
  ∀ M, Effect M → ∀ a b, ∃ W, Allowed (UnitaryClock.total C) W ∧
    mixture C x y p d M a b W ≤ v

def signal (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :=
  (OddScore.edge (ShellSign.list C x d)).im

theorem known (h : Opposite C x y) (e : dot x x = 1) (p : 1/2 ≤ u) (q : u ≤ 1)
    (l : Fin 3 → ℝ) :
    Optimal C x y u l (attenuate u (1/2 + |signal C x l|/Real.sqrt 3)) := by
  obtain ⟨⟨M,r,b,z⟩,j⟩ := OddScore.optimum C e l
  exact ⟨⟨M,r,b,fun a b _ w => attain h z u a b w⟩,fun N g a b => upper h p q (j N g a) b⟩

theorem symmetric (h : Opposite C x y) : Opposite C y x :=
  fun a => by simpa only [neg_neg] using (h (-a)).symm

theorem exchange (h : Optimal C x y (1-u) d v) : Optimal C y x u d v := by
  have r (M a b W) : mixture C y x u d M a b W = mixture C x y (1-u) d M b a W := by
    rw [mixture,mixture]
    ring
  obtain ⟨⟨M,m,n,j⟩,b⟩ := h
  refine ⟨⟨M,m,n,fun a c W w => by rw [r,j c a W w]⟩,fun T e a c => ?_⟩
  obtain ⟨W,w,l⟩ := b T e c a
  exact ⟨W,w,by rw [r];exact l⟩

theorem reverses (h : Opposite C x y) (e : dot x x = 1) (r : dot y y = 1) (l : Fin 3 → ℝ) :
    signal C x l = -signal C y l := by
  obtain ⟨R,j,w⟩ := swap (I:=Fin 3) h 0 0
  let W := UnitaryClock.phases (UnitaryClock.localLaw C) 0
  have g := ShellSign.phase_allowed (UnitaryClock.total C) (UnitaryClock.localLaw C) 0
  have b := congrArg (RayFrame.read (OddMeter.meter (X × X))) (w W l)
  have z : OddMeter.rate C x l (OddMeter.meter (X × X)) 0 (W * R) =
      OddMeter.rate C y (-l) (OddMeter.meter (X × X)) 0 W := b
  have t := RayFrame.reflected (OddScore.mirror C y l) OddPower.turn
  rw [OddMeter.formula C e _ _ (UnitaryAverage.compose g.1 j.1),OddMeter.formula C r _ _ g.1,
    OddScore.edge,OddScore.edge,t,Complex.conj_im,add_right_inj,div_left_inj'
      (by positivity : Real.sqrt 3 ≠ 0)] at z
  exact z

theorem tradeoff (h : Opposite C x y) (e : dot x x = 1) (r : dot y y = 1)
    (p : 0 ≤ u) (q : u ≤ 1) (l : Fin 3 → ℝ) :
    Optimal C x y u l (1/2 + |2*u-1| * (|signal C x l|/Real.sqrt 3)) := by
  rcases le_total (1/2) u with b|b
  · rw [abs_of_nonneg (show 0 ≤ 2*u-1 by linarith)]
    simpa only [attenuate,add_sub_cancel_left] using known h e b q l
  have g := known (symmetric h) r (u:=1-u) (by linarith) (by linarith) l
  rw [abs_of_nonpos (show 2*u-1 ≤ 0 by linarith),show -(2*u-1) = 2*(1-u)-1 by ring,
    reverses h e r,abs_neg]
  simpa only [attenuate,add_sub_cancel_left] using exchange g

end ClockNetwork.OddFlip
