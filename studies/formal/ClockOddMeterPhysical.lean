import Formal.ClockOddMeterSigned

/-!
The lab meter requires no knowledge of the energy levels or gaps. Its yes rate is a signed function of the cycle, and the reversed list has the complementary rate for any common origin and basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMeter
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)
open CycleProbe (omega)
open OddScore (link edge)
variable {Z : Type} [Fintype Z] {P Q : Operator Z} {ρ : Mat Z} {z : ℂ}

def rate (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (M : Operator (Fin 3 → X × X))
    (t : ℝ) (W : Mat (X × X)) :=
  RayFrame.read M (ShellSign.inputs C x d t W)

theorem formula (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ)
    (t : ℝ) {W : Mat (X × X)} (w : BasisChange W) :
    rate C x d (meter (X × X)) t W = 1/2 + (edge (ShellSign.list C x d)).im/Real.sqrt 3 := by
  rw [rate,ShellSign.underlying,signed (ShellSign.normal (UnitaryClock.encoded C)
    (ShellSign.prepared C e d)) (UnitaryAverage.compose w (UnitaryClock.shift _ _)),
    OddScore.edge,ShellSign.loop (UnitaryClock.encoded C)]
  rfl

theorem flip (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ)
    (t : ℝ) {W : Mat (X × X)} (w : BasisChange W) (M : Operator (Fin 3 → X × X)) :
    rate C x d (1-M) t W = 1 - rate C x d M t W := by
  unfold rate RayFrame.read
  apply Epoch.other
  rw [ShellSign.underlying]
  exact RayFrame.prepared (ShellSign.normal (UnitaryClock.encoded C) (ShellSign.prepared C e d))
    (UnitaryAverage.compose w (UnitaryClock.shift _ _))

def device (X : Type) [Fintype X] (a : ℝ) := if 0 < a then meter X else 1-meter X

theorem negative {D : Mat Z} (q : Commute D (mat P)) : Commute D (mat (1-P)) := by
  rw [BinarySign.mat,map_sub,LinearMap.toMatrix'_one]
  exact (Commute.one_right _).sub_right q

theorem fits (X : Type) [Fintype X] (a : ℝ) : Fits (device X a) := by
  unfold device
  split
  · exact legal X
  refine ⟨Abstain.complement (legal X).1,fun F => ?_⟩
  exact negative ((legal X).2 F)

theorem complementary (C : Model U) (e : dot x x = 1) (a : ℝ) (d : Fin 3 → ℝ)
    (t : ℝ) {W : Mat (X × X)} (w : BasisChange W) :
    1 - rate C x (-d) (device (X × X) a) t W = rate C x d (device (X × X) a) t W := by
  have r : edge (ShellSign.list C x (-d)) = conj (edge (ShellSign.list C x d)) :=
    RayFrame.reflected (OddScore.mirror C x d) _
  unfold device
  split <;> simp only [flip C e _ t w,formula C e _ t w,r,Complex.conj_im] <;> ring

end ClockNetwork.OddMeter
