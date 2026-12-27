import Formal.ClockBlindStepSignal

/-!
Two labelled slots give an unsigned swap probability. Only their difference enters, also when the whole calendar runs backwards.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindStep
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
variable {d : I → Fin 3} {W : Mat Lab} {T : Operator Z} {H : Mat Z}
variable {M : Operator (I → Lab)} {k n : ℕ}
open OddProbe (slots)
open BatchRead (Layout size)
open Polynomial
variable {P : ℝ[X]}
variable {f g : ℝ → ℝ → ℝ}
open PortRead (state prepared gain factor Response)
variable {i j : Fin 3} {S : Set ℝ}

local instance (priority := 2000) : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x=y)

def pair (i j : Fin 3) : Fin 2 → Fin 3 := ![i,j]

def rate (i j : Fin 3) (t p : ℝ) := PortRead.gain (slots t j - slots t i) * PortPoly.overlap p

theorem together (p a : ℝ) (W : Mat Lab) (d : Fin 2 → ℝ) :
    state p d a W = state p (PortRead.two (d 1 - d 0)) (a+d 0) W := by
  funext i
  have e : a+d i = a+d 0+PortRead.two (d 1-d 0) i := by
    fin_cases i
    · change a+d 0 = a+d 0+0
      exact (add_zero _).symm
    change a+d 1 = a+d 0+(d 1-d 0)
    ring
  simp only [PortRead.state,ShellSign.inputs,e]

theorem yes (i j : Fin 3) (h : p ∈ Set.Icc (0:ℝ) 1)
    (w : Allowed (UnitaryClock.total OddFlip.clock) W) (t a : ℝ) :
    RayFrame.read PortRead.antisymmetric (state p (date (pair i j) t) a W) = rate i j t p ∧
    RayFrame.read PortRead.antisymmetric (state p (-date (pair i j) t) a W) = rate i j t p := by
  rw [together p a W (date _ _),together p a W (-date _ _),PortRead.yes h w,PortRead.yes h w]
  constructor
  · rfl
  change PortRead.gain (-slots t j - -slots t i)*_ = _
  rw [show -slots t j - -slots t i = -(slots t j - slots t i) by ring,PortRead.gain,Real.cos_neg]
  rfl

theorem number (t p : ℝ) :
    rate 0 1 t p = PortRead.gain t*PortPoly.overlap p ∧
    rate 2 1 t p = PortRead.gain t*PortPoly.overlap p ∧
    rate 0 2 t p = PortRead.gain (2*t)*PortPoly.overlap p := by
  unfold rate
  rw [show slots t 0 = 0 by rfl,show slots t 1 = t by rfl,show slots t 2 = t+t by rfl,
    sub_zero,sub_zero,show t-(t+t) = -t by ring,← two_mul]
  simp [PortRead.gain]

end ClockNetwork.BlindStep
