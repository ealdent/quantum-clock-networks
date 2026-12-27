import Formal.ClockRegisterSource
import Formal.ClockRegisterMeter

/-!
Measure a time label on A and contract the remaining physical
density matrix. Every label has nonzero probability. Reading
the corresponding time basis on B yields the label with certainty.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
variable (A B : Family (ZMod d) X)
variable (t j : ZMod d)

theorem paired_column (y : X) :
    (fun x => shared A B (x,y)) = expand A.vec (fun k => amp d * B.vec k y) := by
  funext x
  refine sum_congr rfl fun i _ => ?_
  change amp d * (A.vec i x * B.vec i y) = _
  ring

theorem post_matrix (x y : X) :
    A.detector.post t (Function.curry (shared A B)) x y =
    (1/(d:ℂ))*projector (B.vec t) (B.vec t) x y := by
  change A.detector.effect t (fun i => shared A B (i,y)) (fun i => shared A B (i,x)) = _
  rw [paired_column,paired_column,A.reads_expansion,map_mul,amp_real,← amp_norm,projector]
  ring

def conditionedMatrix (A : Family (ZMod d) X) (w : X × X → ℂ) (t : ZMod d) :=
  fun x y => (d:ℂ)*A.detector.post t (Function.curry w) x y

theorem sample_exact :
    conditionedMatrix (direct A) (shared A B) t =
      projector ((inverse B).vec t) ((inverse B).vec t) := by
  funext x y
  rw [conditionedMatrix,← time_decomposition A B,post_matrix,← mul_assoc,
    mul_one_div_cancel (by exact_mod_cast NeZero.ne d),one_mul]

theorem joint_table :
    (inverse B).detector.outcome j
      ((direct A).detector.post t (Function.curry (shared A B))) =
      if t = j then 1/(d:ℂ) else 0 := by
  let M := inverse B
  let R := projector (M.vec t) (M.vec t)
  have a : (direct A).detector.post t (Function.curry (shared A B)) =
      fun x y => (1/(d:ℂ))*R x y + 0*R x y := by
    funext x y
    rw [← time_decomposition A B,post_matrix,zero_mul,add_zero]
  rw [a,Meter.outcome_linear,zero_mul,add_zero]
  change 1/(d:ℂ)*M.detector.outcome j (projector _ _) = _
  rw [Meter.pure,M.reads_basis]
  split <;> simp

theorem fair_label :
    ∑ j, (inverse B).detector.outcome j
      ((direct A).detector.post t (Function.curry (shared A B))) = 1/(d:ℂ) := by
  simp [joint_table]

theorem perfect :
    (inverse B).detector.outcome j (conditionedMatrix (direct A) (shared A B) t) =
      if t = j then 1 else 0 := by
  rw [sample_exact,Meter.pure,Family.reads_basis]

end ClockNetwork.Register
