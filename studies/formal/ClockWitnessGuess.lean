import Formal.ClockWitnessAgreement

/-!
Measure the first clock, trace out the second, and ask an
arbitrary meter on the memory to identify the reading. No
symmetry condition is imposed on the memory meter.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Witness
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X) (Q : Meter d Y)
variable (w : Tags d Y)

def seen (u : (X × X) × Y → ℂ) (t : ZMod d) : Twin Y := fun y z =>
  ∑ b, (direct A).detector.effect t (fun a => u ((a,b),z)) (fun a => u ((a,b),y))

def guess (u : (X × X) × Y → ℂ) := (∑ t, Q.outcome t (seen A u t)).re
def score (Q : Meter d Y) (w : Tags d Y) := ∑ t, (Q.effect t (w t) (w t)).re

omit [Fintype Y] in
theorem clock_column (b : X) (y : Y) :
    (fun a => state A B w ((a,b),y)) =
      expand (direct A).vec (fun t => w t y * (inverse B).vec t b) := by
  funext a
  refine sum_congr rfl fun t _ => ?_
  change w t y * ((direct A).vec t a * (inverse B).vec t b) = _
  ring

omit [Fintype Y] in
theorem observed (t : ZMod d) :
    seen A (state A B w) t = projector (w t) (w t) := by
  funext y z
  have k : dot ((inverse B).vec t) ((inverse B).vec t) = 1 :=
    ((inverse B).orth t t).trans (if_pos rfl)
  rw [seen,← mul_one (projector _ _ y z),← k,dot,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [clock_column,clock_column,Family.reads_expansion,map_mul,projector];ring

theorem guess_score : guess A Q (state A B w) = score Q w := by
  simp only [guess,observed,Meter.pure,Complex.re_sum,score]

theorem chance (v : Y → ℂ) :
    score Q (fun _ => amp d • v) = weight v / d := by
  have h (t : ZMod d) : Q.effect t (amp d • v) (amp d • v) =
      ↑(Complex.normSq (amp d)) * Q.effect t v v := by
    change Q.effect t (fun y => amp d * v y) (fun y => amp d * v y) = _
    rw [Q.scaled,← Q.adjoint,Q.scaled,map_mul,Q.adjoint,← mul_assoc,Complex.mul_conj]
  simp only [score,h,← Complex.re_sum,← mul_sum,Q.total,dot_self,← Complex.ofReal_mul,
    Complex.ofReal_re,amp_unit,one_div,inv_mul_eq_div]

end ClockNetwork.Witness
