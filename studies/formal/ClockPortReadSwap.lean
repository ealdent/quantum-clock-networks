import Formal.ClockPortReadScale

/-!
The antisymmetric two-port outcome sees the population overlap without a direction sign. The same rate holds on the reversed pair.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open OddFlip (qubit binary weights vector)
open ShellSign (Allowed)
open ToneRead (spin)
open PortPoly (Lab Wins Witness overlap skew)
open scoped Matrix ComplexConjugate Real
open BinarySign (mat)
open Filter Topology
variable {p t a u v : ℝ} {I Z : Type} [Fintype I] [Fintype Z]
variable {d : I → ℝ} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}

def state (p : ℝ) (d : I → ℝ) (a : ℝ) (W : Mat Lab) :=
  ShellSign.inputs OddFlip.clock (qubit p) d a W

theorem weights_eq (h : p ∈ Set.Icc (0:ℝ) 1) :
    OddLag.weight OddFlip.clock (qubit p) = weights p :=
  OddFlip.probability OddFlip.bounded (OddFlip.nonnegative h.1 h.2)

theorem prepared (h : p ∈ Set.Icc (0:ℝ) 1) (w : Allowed (UnitaryClock.total OddFlip.clock) W)
    (d : I → ℝ) (a : ℝ) : State (RayFrame.joint (state p d a W)) :=
  (ShellSign.state OddFlip.clock (OddFlip.ready h.1 h.2) d a w).1

local instance (priority := 2000) : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x=y)

def two (t : ℝ) : Fin 2 → ℝ := ![0,t]
def swap := finRotate 2
def antisymmetric := detector (shuffle Lab swap) (-1)

theorem allowed : Fits antisymmetric := by
  have z : Complex.normSq (-1) = 1 := by simp
  exact ⟨legal (moves Lab swap) z,fun F => conserving F _ _⟩

theorem trace (h : p ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    loopValue swap (ShellSign.list OddFlip.clock (qubit p) (two t)) =
      ((1-2*gain t*overlap p:ℝ):ℂ) := by
  rw [← length]
  simp only [loopValue,Fin.prod_univ_two,swap,show finRotate 2 0 = 1 by rfl,
    show finRotate 2 1 = 0 by rfl,OddLag.dates,weights_eq h,
    show two t 0 = 0 from rfl,show two t 1 = t from rfl,sub_zero,zero_sub,
    OddLag.negative,Complex.normSq_eq_conj_mul_self]
  rfl

theorem yes (h : p ∈ Set.Icc (0:ℝ) 1) (w : Allowed (UnitaryClock.total OddFlip.clock) W)
    (a t : ℝ) :
    RayFrame.read antisymmetric (state p (two t) a W) = gain t * overlap p := by
  have k := ShellSign.prepared OddFlip.clock (OddFlip.ready h.1 h.2) (two t)
  rw [state,ShellSign.underlying,antisymmetric,RayFrame.probability_eq
    (ShellSign.normal (UnitaryClock.encoded OddFlip.clock) k)
    (UnitaryAverage.compose w.1 (UnitaryClock.shift _ _)),
    ShellSign.loop (UnitaryClock.encoded OddFlip.clock),trace h,neg_one_mul,
    Complex.neg_re,Complex.ofReal_re]
  ring

theorem reverse (h : p ∈ Set.Icc (0:ℝ) 1) (w : Allowed (UnitaryClock.total OddFlip.clock) W)
    (a t : ℝ) :
    RayFrame.read antisymmetric (state p (-(two t)) a W) = gain t * overlap p := by
  have l : -(two t) = two (-t) := by funext i;fin_cases i <;> simp [two]
  rw [l,yes h w,gain,gain,Real.cos_neg]

end ClockNetwork.PortRead
