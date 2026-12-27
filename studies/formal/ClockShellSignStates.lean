import Formal.ClockShellSignCalendar

/-!
The joint density matrix seen by a conserving reader is normalized and stationary, even when its frame mixes the chosen code with unused states of the same total energy.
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

theorem under_frame (y : Allowed L W) {A : Mat Y} (p : ExchangeRead.Stationary L A) :
    ExchangeRead.Stationary L (changeBasis W A) := by
  have k : Commute (Epoch.law L) Wᴴ := by
    apply Epoch.diagonal_law
    intro i j h
    exact (Epoch.stationary y.2 _ _ (by simpa [Matrix.conjTranspose_apply] using h :
      W j i ≠ 0)).symm
  exact Epoch.stationary ((y.2.mul_right (Epoch.diagonal_law p)).mul_right k)

omit [Fintype Y] in
theorem grouped {A : I → Mat Y} (p : ∀ i, ExchangeRead.Stationary L (A i)) :
    ExchangeRead.Stationary (RayFrame.energy I L) (joint A) := by
  intro x y h
  rw [RayFrame.joint,prod_ne_zero_iff] at h
  exact sum_congr rfl fun i r => p i (x i) (y i) (h i r)

theorem state (C : Model U) (e : dot x x = 1) (a : I → ℝ) (t : ℝ)
    {W : Mat (X × X)} (h : Allowed (total C) W) :
    State (joint (inputs C x a t W)) ∧
    ExchangeRead.Stationary (RayFrame.energy I (total C)) (joint (inputs C x a t W)) := by
  constructor
  · rw [underlying]
    exact RayFrame.prepared (normal (UnitaryClock.encoded C) (prepared C e a))
      (UnitaryAverage.compose h.1 (UnitaryClock.shift _ _))
  apply grouped
  intro i
  have w : State (ray x) := ⟨ray_psd _,by rw [trace_ray,← dot_self,e]⟩
  exact under_frame h (UnitaryClock.physical C w (t+a i)).2.1

end ClockNetwork.ShellSign
