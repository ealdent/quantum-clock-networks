import Formal.ClockOddMeterAverage

/-!
Use a fair choice between the positive cycle sector and the complement of the negative one. This cancels the sign-even signal separately in each direction.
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

def test (X : Type) [Fintype X] (z : ℂ) :=
  FrameShell.meter (link X) (CycleProbe.test X z)

def meter (X : Type) [Fintype X] := average (test X (conj omega)) (1-test X omega)

theorem valid (X : Type) [Fintype X] (h : CycleProbe.Root z) : Fits (test X z) :=
  ⟨Storage.yes_effect (FrameShell.sharp (OddScore.iso X) (CycleProbe.sharp X h)),
    OddScore.preserves (fun F => CycleProbe.legal F z)⟩

theorem legal (X : Type) [Fintype X] : Fits (meter X) := by
  have q := valid X CycleProbe.other
  have p := valid X CycleProbe.primitive
  exact ⟨effect q.1 (Abstain.complement p.1),fun F => commutes (q.2 F) (p.2 F)⟩

theorem read (h : Normal f) (w : BasisChange U) (z : ℂ) :
    RayFrame.read (test X z) (view f U) =
      CycleProbe.read z (ray (f 0)) (ray (f 1)) (ray (f 2)) := by
  rw [RayFrame.read,OddScore.ports,test,FrameShell.correct (OddScore.iso X),OddScore.source,
    OddScore.bundle,ThreeSymmetry.changes]
  exact CycleProbe.unchanged (OddScore.available h 0) (OddScore.available h 1)
    (OddScore.available h 2) w z

theorem signed (h : Normal f) (w : BasisChange U) :
    RayFrame.read (meter X) (view f U) = 1/2 + (edge f).im/Real.sqrt 3 := by
  have q := CycleProbe.imaginary (OddScore.available h 0) (OddScore.available h 1)
    (OddScore.available h 2)
  rw [OddScore.phase] at q
  rw [RayFrame.read,meter,affine _ _ (RayFrame.prepared h w)]
  change (RayFrame.read (test X (conj omega)) (view f U) + 1 -
    RayFrame.read (test X omega) (view f U))/2 = _
  rw [read h w,read h w,← q]
  have t : 0 < Real.sqrt 3 := by positivity
  field_simp
  ring

end ClockNetwork.OddMeter
