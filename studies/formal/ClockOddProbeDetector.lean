import Formal.ClockOddProbeLaw

/-!
Two fixed conserved tests of equally spaced triples return the two real coordinates of the same complex triangle. Neither measurement depends on the source, energy levels, date or frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddLag (moment First mass)
open OddPeak (cosLevels harmonicSum Quiet)
open Real (cos sin arccos)
open scoped Real ComplexConjugate
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {p f θ : X → ℝ} {q g φ : Y → ℝ}
variable {k j n m : ℕ} {R : ℝ}
open UnitaryClock (Model)
variable {U : Mat X} {C : Model U} {x y : X → ℂ}
variable {a t : ℝ} {z w : ℂ}
open UnitaryAverage (BasisChange)
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {W : Mat (X × X)} {b : Bool}

def slots (t : ℝ) : Fin 3 → ℝ := ![0,t,t+t]
def value (C : Model U) (x : X → ℂ) :=
  probe (OddLag.weight C x) (OddFlip.levels C x)
def meter (X : Type) [Fintype X] (b : Bool) :=
  if b then OddMeter.meter X else OddMeter.test X 1

def target (z : ℂ) (b : Bool) :=
  if b then 1/2 + z.im/Real.sqrt 3 else (1+2*z.re)/3

theorem edge (C : Model U) (x : X → ℂ) (t : ℝ) :
    OddScore.edge (ShellSign.list C x (slots t)) = value C x t := by
  have h : slots t = OddPower.dates (OddPower.three 1 1) t := by
    funext i
    fin_cases i <;> simp [slots,OddPower.dates,OddPower.three,add_mul]
  rw [h,value,OddFlip.levels,triangle,← OddPower.triple]
  rfl

theorem available (X : Type) [Fintype X] (b : Bool) : Fits (meter X b) := by
  cases b
  · exact OddMeter.valid X CycleProbe.plain
  exact OddMeter.legal X

theorem identify : target z = target w ↔ z = w := by
  constructor
  · intro h
    have r := congrFun h false
    have s := congrFun h true
    simp only [target,Bool.false_eq_true,if_false,if_true] at r s
    rw [add_right_inj,div_left_inj' (by positivity : Real.sqrt 3 ≠ 0)] at s
    exact Complex.ext (by linarith) s
  exact fun h => h ▸ rfl

theorem rates (C : Model U) (e : dot x x = 1) (b : Bool) (t a : ℝ) (w : BasisChange W) :
    OddMeter.rate C x (slots t) (meter (X × X) b) a W = target (value C x t) b := by
  cases b
  · have h := ShellSign.normal (UnitaryClock.encoded C) (ShellSign.prepared C e (slots t))
    rw [OddMeter.rate,ShellSign.underlying,meter,if_neg Bool.false_ne_true,
      OddMeter.read h (UnitaryAverage.compose w (UnitaryClock.shift _ _)),
      CycleProbe.real_part (OddScore.available h _) (OddScore.available h _)
        (OddScore.available h _),OddScore.phase,OddScore.edge,
      ShellSign.loop (UnitaryClock.encoded C)]
    change (1+2*(OddScore.edge (ShellSign.list C x (slots t))).re)/3 = _
    rw [edge]
    rfl
  rw [meter,if_pos rfl,OddMeter.formula C e _ _ w,edge]
  rfl

end ClockNetwork.OddProbe
