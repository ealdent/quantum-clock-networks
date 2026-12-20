import Formal.ClockRelativeClockRobust
import Formal.ClockCycleSpreadResult

/-!
A comparison that needs no individual sign convention. For sources with the same sign of the imaginary cycle trace it equals the fully calibrated optimum, including when both marks are negative.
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

def device (X Y : Type) [Fintype X] [Fintype Y] :=
  ParityRead.agree (OddMeter.meter (X × X)) (OddMeter.meter (Y × Y))

theorem invert {A : Type} [Fintype A] {D : Type} [Fintype D]
    (P : Operator A) (Q : Operator D) :
    ParityRead.agree (1-P) (1-Q) = ParityRead.agree P Q := by
  simp only [ParityRead.agree,BatchRead.branch,sub_sub_cancel,BinarySign.mat,
    map_sub,LinearMap.toMatrix'_one]
  rw [add_comm]

theorem calibrated (h : 0 < mark C x d ↔ 0 < mark B y l) :
    device X Y = RelativeClock.compare C x d B y l := by
  rw [device,RelativeClock.compare,RelativeClock.reader,RelativeClock.reader,
    OddMeter.device,OddMeter.device]
  by_cases j : 0 < mark C x d
  · rw [if_pos j,if_pos (h.mp j)]
  rw [if_neg j,if_neg (mt h.mpr j),invert]

theorem common (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ)
    (B : Model V) (g : dot y y = 1) (l : Fin 3 → ℝ) (z : 0 < mark C x d ↔ 0 < mark B y l)
    (p q : Order) (r : parity p = parity q) (t s : ℝ) (w : BasisChange W) (o : BasisChange R)
    (u v : Bool) :
    success (device X Y) C x d p t W B y l q s R u v = value C x d B y l := by
  rw [calibrated z]
  exact RelativeClock.aligned C h d B g l p q r u v t s w o

theorem fits (X Y : Type) [Fintype X] [Fintype Y] : RelativeClock.fits (device X Y) :=
  ⟨ParityRead.valid (OddMeter.legal _).1 (OddMeter.legal _).1,fun F J =>
    ParityRead.conserve ((OddMeter.legal _).2 F) ((OddMeter.legal _).2 J)⟩

theorem twins (C : Model U) (h : dot x x = 1) (d : Fin 3 → ℝ) (p q : Order)
    (r : parity p = parity q) (t s : ℝ) {R : Mat (X × X)}
    (w : BasisChange W) (o : BasisChange R) (u v : Bool) :
    success (device X X) C x d p t W C x d q s R u v = 1/2 + 2*(mark C x d)^2/3 := by
  rw [common C h d C h d Iff.rfl p q r t s w o u v,RelativeClock.value,RelativeClock.bias,
    ← pow_two,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),mul_pow,sq_abs]
  ring

end ClockNetwork.TwinCompass
