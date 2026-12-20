import Formal.ClockRelativeClockFrame

/-!
A cycle meter has a centered response with three factors. The clock supplies a bias, the unknown permutation supplies a common parity and the experiment supplies its sign.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RelativeClock
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions)
open UnitaryClock (Model)
open ShellSign (Allowed)
open ParityRead (agree)
open OddScore (edge)
open BlindFrame (repeatOn)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U : Mat X} {V : Mat Y} {C : Model U} {B : Model V}
variable {x : X → ℂ} {y : Y → ℂ}
variable {W : Mat (X × X)} {R : Mat (Y × Y)}
variable {d l : Fin 3 → ℝ} {t s a b : ℝ}
local instance (priority := 2000) : DecidableEq (Fin 3) := fun i j => Classical.propDecidable (i=j)
local instance (priority := 2100) : DecidableEq (X × X) := fun i j => Classical.propDecidable (i=j)

def reader (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :=
  OddMeter.device (X × X) (mark C x d)

def trial (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) (p : Order) (a : Bool)
    (t : ℝ) (W : Mat (X × X)) := sample C x (schedule d p a) t W

theorem legal (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :
    RayFrame.Fits (reader C x d) := OddMeter.fits _ _

theorem calibrated (C : Model U) (e : dot x x = 1) (d : Fin 3 → ℝ)
    (p : Order) (a : Bool) (t : ℝ) (w : BasisChange W) :
    2*probability (reader C x d) (trial C x d p a t W)-1 =
      sign a * parity p * bias C x d := by
  have h : OddMeter.rate C x (schedule d p a) (OddMeter.meter (X × X)) t W =
      1/2 + (sign a * (parity p * mark C x d))/Real.sqrt 3 := by
    rw [← relabel]
    exact OddMeter.formula C e _ t w
  change 2*OddMeter.rate C x (schedule d p a) (reader C x d) t W-1 = _
  rw [reader,OddMeter.device,bias]
  split
  · rename_i y
    rw [h,abs_of_pos y]
    ring
  rename_i y
  rw [OddMeter.flip C e _ t w,h,abs_of_nonpos (le_of_not_gt y)]
  ring

theorem gain_nonnegative (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) : 0 ≤ bias C x d := by
  unfold bias
  positivity

theorem gain_positive (C : Model U) (x : X → ℂ) (d : Fin 3 → ℝ) :
    0 < bias C x d ↔ mark C x d ≠ 0 := by
  rw [bias,div_pos_iff_of_pos_right (by positivity),mul_pos_iff_of_pos_left two_pos,
    abs_pos]

end ClockNetwork.RelativeClock
