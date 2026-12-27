import Formal.ClockOddFlipFrame

/-!
Restrict the observer to a common unknown laboratory frame for all source choices and both signs. The compact group admits a worst frame for every fixed calendar and effect.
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

theorem together (w : Allowed (UnitaryClock.total C) W) (r : Allowed (UnitaryClock.total C) R) :
    Allowed (UnitaryClock.total C) (W * R) :=
  ⟨UnitaryAverage.compose w.1 r.1,w.2.mul_right r.2⟩

theorem compact (C : Model U) :
    IsCompact {W | Allowed (UnitaryClock.total C) W} := by
  have e : IsClosed {W | Commute (Epoch.law (UnitaryClock.total C)) W} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  exact (UnitaryAverage.bases (X × X)).inter_right e

theorem continuous (C : Model U) (x : X → ℂ) (d : I → ℝ) (M : Operator (I → X × X))
    (t : ℝ) : Continuous (ShellSign.outcome C x d (-d) M t) := by
  have j (z : I → ℝ) : Continuous (ShellSign.inputs C x z t) := by
    refine continuous_pi fun i => ?_
    exact (continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose
  exact (((RayFrame.read_continuous M).comp (j d) |>.add continuous_const).sub
    ((RayFrame.read_continuous M).comp (j (-d)))).div_const _

theorem minimum (C : Model U) (x : X → ℂ) (d : I → ℝ) (M : Operator (I → X × X))
    (t : ℝ) :
    ∃ W, Allowed (UnitaryClock.total C) W ∧
      ∀ R, Allowed (UnitaryClock.total C) R →
      ShellSign.outcome C x d (-d) M t W ≤ ShellSign.outcome C x d (-d) M t R := by
  have b := ShellSign.phase_allowed (UnitaryClock.total C) (UnitaryClock.localLaw C) 0
  obtain ⟨W,u,j⟩ := (compact C).exists_isMinOn ⟨_,b⟩ (continuous C x d M t).continuousOn
  exact ⟨W,u,fun _ r => j r⟩

omit [Fintype I] in
theorem swap (h : Opposite C x y) (a b : ℝ) :
    ∃ R, Allowed (UnitaryClock.total C) R ∧ ∀ W (d : I → ℝ),
      ShellSign.inputs C x d a (W*R) = ShellSign.inputs C y (-d) b W := by
  obtain ⟨R,r,z⟩ := origins h a b
  refine ⟨R,r,fun W d => ?_⟩
  funext i
  rw [ShellSign.inputs,ShellSign.inputs,compose,z,Pi.neg_apply]

end ClockNetwork.OddFlip
