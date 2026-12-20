import Formal.ClockOddFlipLaw

/-!
A single change of basis conserving total energy transforms the entire stationary-pair family into the reflected source at the opposite date.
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

def path (C : Model U) (x : X → ℂ) (t : ℝ) := drive C t *ᵥ x

theorem compatible (h : Opposite C x y) :
    Compatible (path C x) (fun s => path C y (-s)) (fun s => spin (offset C x y*s)) := by
  constructor
  · intro i
    rw [Complex.normSq_eq_norm_sq,ToneRead.unit,one_pow]
  intro i j
  simp only [path,OddLag.overlap]
  rw [reflect h,neg_sub_neg,neg_sub,ToneRead.conj_spin,← ToneRead.add,
    sub_eq_neg_add,mul_add,mul_neg]

theorem all_dates (h : Opposite C x y) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ ∀ t, changeBasis W (UnitaryClock.source C (ray x) t)
      = UnitaryClock.source C (ray y) (-t) := by
  obtain ⟨V,u,r⟩ := align (compatible h)
  have a := UnitaryClock.encoded C
  refine ⟨_,⟨FrameShell.extended a u,FrameShell.law (UnitaryClock.shell C) V⟩,fun t => ?_⟩
  rw [UnitaryClock.translate,UnitaryClock.translate,FrameShell.on_image a,RayFrame.send
    (drive C t),RayFrame.send (drive C (-t))]
  exact congrArg (FrameShell.send (embed C)) (r t)

theorem compose (W R A : Mat X) :
    changeBasis (W*R) A = changeBasis W (changeBasis R A) := by
  simp only [changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem move (C : Model U) (x : X → ℂ) (a b : ℝ) :
    changeBasis (UnitaryClock.phases (UnitaryClock.localLaw C) a)
      (UnitaryClock.source C (ray x) b) = UnitaryClock.source C (ray x) (a+b) := by
  rw [UnitaryClock.source,UnitaryClock.source,UnitaryClock.phase_action,
    UnitaryClock.phase_action,← compose,← UnitaryClock.sum_time]

theorem origins (h : Opposite C x y) (a b : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧ ∀ t, changeBasis W
      (UnitaryClock.source C (ray x) (a+t)) = UnitaryClock.source C (ray y) (b + -t) := by
  obtain ⟨W,w,k⟩ := all_dates h
  have r := ShellSign.phase_allowed (UnitaryClock.total C) (UnitaryClock.localLaw C) (b+a)
  refine ⟨_,⟨UnitaryAverage.compose r.1 w.1,r.2.mul_right w.2⟩,fun t => ?_⟩
  rw [compose,k,move,show b+a+ -(a+t) = b + -t by ring]

end ClockNetwork.OddFlip
