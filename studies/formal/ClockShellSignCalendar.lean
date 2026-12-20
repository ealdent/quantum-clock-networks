import Formal.ClockShellSignOrigin

/-!
Relate actual input density matrices at arbitrary real dates to the vectors used by the common-frame theorem. Both hypotheses use the same unknown time origin and frame.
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

def list (C : Model U) (x : X → ℂ) (a : I → ℝ) (i : I) := drive C (a i) *ᵥ x

def inputs (C : Model U) (x : X → ℂ) (a : I → ℝ) (t : ℝ) (W : Mat (X × X)) :=
  fun i => changeBasis W (UnitaryClock.source C (ray x) (t+a i))

def outcome (C : Model U) (x : X → ℂ) (a b : I → ℝ) (M : Operator (I → X × X))
    (t : ℝ) (W : Mat (X × X)) :=
  (RayFrame.read M (inputs C x a t W) + 1 - RayFrame.read M (inputs C x b t W)) / 2

def Detectable (C : Model U) (x : X → ℂ) (a b : I → ℝ) :=
  ∃ M, Fits M ∧ ∀ t W, Allowed (total C) W → 1/2 < outcome C x a b M t W

omit [Fintype I] in
theorem prepared (C : Model U) (e : dot x x = 1) (a : I → ℝ) : Normal (list C x a) :=
  fun i => (preserve (UnitaryClock.unitary C.valid C.F (a i)) x x).trans e

omit [Fintype I] in
theorem underlying (C : Model U) (x : X → ℂ) (a : I → ℝ) (t : ℝ) (W : Mat (X × X)) :
    inputs C x a t W =
      view (record (embed C) (list C x a)) (W * UnitaryClock.phases (localLaw C) t) := by
  funext i
  have g : drive C (t+a i) = drive C t * drive C (a i) := UnitaryClock.group C.valid _ _ _
  rw [inputs,UnitaryClock.translate,RayFrame.send,projector,g,view,record,list,
    RayFrame.send,RayFrame.send]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (UnitaryClock.phases _ _),UnitaryClock.relative,Matrix.mul_assoc]

theorem actual (C : Model U) (x : X → ℂ) (a b : I → ℝ) (M : Operator (I → X × X))
    (t : ℝ) (W : Mat (X × X)) :
    outcome C x a b M t W =
      score (embed C) (localLaw C) M (list C x a) (list C x b) t W := by
  rw [outcome,underlying,underlying]
  rfl

end ClockNetwork.ShellSign
