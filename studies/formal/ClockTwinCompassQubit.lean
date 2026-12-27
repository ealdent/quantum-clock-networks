import Formal.ClockTwinCompassBound

/-!
Two identical, asymmetrically populated qubits attain the universal ceiling at a third of a cycle. The same device works for the reflected population and all smaller nonzero spacings through half a cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.TwinCompass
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
variable {I : Type} [Fintype I] {δ ε : ℝ}
open RelativeClock (Order parity bias mark value trial schedule compare Ports correct success centered)
open OddFlip (clock qubit)
open scoped Real

open OddProbe (slots)
open SpreadPair (step south)
variable {p : ℝ}

theorem signal (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    mark clock (qubit p) (slots t) = 2*Real.sin t*PortRead.gain t*PortPoly.skew p := by
  rw [RelativeClock.mark,OddProbe.edge,OddProbe.value,OddFlip.levels,OddProbe.triangle,
    PortRead.weights_eq h]
  exact PortRead.angle p t

theorem active (h : p ∈ Set.Ioo (0:ℝ) 1) (z : p ≠ 1/2) (e : t ∈ Set.Ioo (0:ℝ) π) :
    mark clock (qubit p) (slots t) ≠ 0 := by
  rw [signal (Set.Ioo_subset_Icc_self h),PortPoly.skew,PortPoly.overlap]
  have u := Real.sin_pos_of_pos_of_lt_pi e.1 e.2
  have v := (PortRead.gains e).1
  have a := h.1
  have b := sub_pos.mpr h.2
  have c : 1-2*p ≠ 0 := by intro w;apply z;linarith
  exact mul_ne_zero (by positivity) (mul_ne_zero (by positivity) c)

theorem wins (h : p ∈ Set.Ioo (0:ℝ) 1) (z : p ≠ 1/2) (e : t ∈ Set.Ioo (0:ℝ) π)
    (i j : Order) (r : parity i = parity j) (a b : ℝ) {W R : Mat PortPoly.Lab}
    (w : BasisChange W) (o : BasisChange R) (u v : Bool) :
    1/2 < success (device (Fin 2) (Fin 2))
      clock (qubit p) (slots t) i a W clock (qubit p) (slots t) j b R u v := by
  rw [twins clock (OddFlip.ready h.1.le h.2.le) _ i j r a b w o]
  exact lt_add_of_pos_right _ (div_pos (mul_pos two_pos (sq_pos_of_ne_zero (active h z e)))
    (by norm_num))

theorem weights : south ∈ Set.Icc (0:ℝ) 1 := by
  unfold SpreadPair.south
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]

theorem maximum_mark :
    mark clock (qubit south) (slots step) = 1/4 := by
  rw [signal weights,PortRead.gain,PortPoly.skew,PortPoly.overlap,
    show SpreadPair.step = π-π/3 by unfold SpreadPair.step;ring,
    Real.sin_pi_sub,Real.sin_pi_div_three,Real.cos_pi_sub,Real.cos_pi_div_three,
    SpreadPair.south]
  have j := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  ring_nf
  nlinarith [congrArg (fun x : ℝ => x^2) j]

theorem sharp (i j : Order) (r : parity i = parity j) (a b : ℝ)
    {W R : Mat PortPoly.Lab} (w : BasisChange W) (o : BasisChange R) (u v : Bool) :
    success (device (Fin 2) (Fin 2)) clock (qubit south) (slots step) i a W
      clock (qubit south) (slots step) j b R u v = 13/24 := by
  rw [twins clock (OddFlip.ready weights.1 weights.2) _ i j r a b w o,maximum_mark]
  norm_num

end ClockNetwork.TwinCompass
