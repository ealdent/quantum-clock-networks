import Formal.ClockWitnessMatched

/-!
Compute actual joint probabilities using the complete meters.
In particular the apparatus assigns random answers to weight
outside the selected modes instead of discarding it.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (s t : ZMod d) (u : X × X → ℂ)

def column (y x : X) := u (x,y)
def row (t : ZMod d) := expand (column u) (fun y => conj (B.vec t y))
def response (A B : Family (ZMod d) X) (s t : ZMod d) (u : X × X → ℂ) :=
  B.detector.outcome t (A.detector.post s (Function.curry u))

theorem row_value :
    A.detector.effect s (row B u t) (row B u t) =
      ∑ z, dot (Meter.ket z) (B.vec t) *
        dot (B.vec t) (fun y => A.detector.post s (Function.curry u) y z) := by
  have h (z : X) : dot (Meter.ket z) (B.vec t) = B.vec t z := by
    simp [dot,Meter.ket]
  rw [row,effect_sum]
  simp only [starRingEnd_self_apply,h]
  refine sum_congr rfl fun x _ => ?_
  rw [dot,mul_sum]
  exact sum_congr rfl fun y _ => mul_assoc ..

def subtotal (t : ZMod d) := A.detector.effect s (row B u t) (row B u t)

theorem joint :
    response A B s t u = subtotal A B s u t +
      ((∑ z, A.detector.effect s (column u z) (column u z)) -
        ∑ j, subtotal A B s u j) / (d:ℂ) := by
  have a (z : X) : dot (Meter.ket z) (fun y => A.detector.post s (Function.curry u) y z) =
      A.detector.effect s (column u z) (column u z) := by
    simp [dot,Meter.ket,Meter.post]
    rfl
  change (∑ z, B.element t _ _) = _
  simp only [Family.element,sum_add_distrib,← sum_div,sum_sub_distrib,a,subtotal,row_value]
  rw [sum_comm (f:=fun j z => dot (Meter.ket z) (B.vec j) *
        dot (B.vec j) (fun y => A.detector.post s (Function.curry u) y z))]
  have k (v w : X → ℂ) : dot (B.coefficients v) (B.coefficients w) =
      ∑ i, dot v (B.vec i) * dot (B.vec i) w := by
    rw [dot]
    exact sum_congr rfl fun i _ => by simp only [Family.coefficients,dual]
  simp only [k]

end ClockNetwork.Witness
