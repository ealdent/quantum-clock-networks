import AntisymAlgebra
import ExpandingTilt

/-! # Local phase covariance of a commutator tested by a third multiplier

The shift may move the phase itself. It suffices that the antisymmetric
probe acceleration commute with that phase.
-/
noncomputable section
namespace ADM.Quantum.Response.Antisym
open TorusSpace Wheeler HJ Retarded
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

private def K (a : L) (A : Op) : Op := br A (mult a)
private def pair (f : L) (A B : Op) : Op := K f (br A B)

variable (a f : L) (A B : Op)
private theorem K_add : K a (A+B) = K a A + K a B := left_add _ _ _
private theorem K_zero : K a 0 = 0 := left_zero _
private theorem K_pair : K a (pair f A B) = pair f (K a A) B + pair f A (K a B) := by
  rw [pair,K,K,swap_right _ _ _ (position_commute f a),jacobi A B (mult a),left_add]
  rfl

private theorem zero_left : pair f 0 B = 0 := by rw [pair,left_zero,K_zero]
private theorem zero_right : pair f A 0 = 0 := by rw [pair,right_zero,K_zero]

theorem tilt_double (z : ℂ) (hA : Twice A) (hB : Twice B)
    (e : br (br (br A B) (mult f)) (mult a) = 0) :
    br (br (tilt z a A) (tilt z a B)) (mult f) = br (br A B) (mult f) := by
  have p : K a (K a (K a A)) = 0 := hA a a a
  have q : K a (K a (K a B)) = 0 := hB a a a
  have e₁ : K a (pair f A B) = 0 := e
  rw [K_pair] at e₁
  have e₂ := congrArg (K a) e₁
  simp only [K_add,K_pair,K_zero] at e₂
  have e₃ := congrArg (K a) e₂
  simp only [K_add,K_pair,K_zero,p,q,zero_left,zero_right,zero_add,add_zero] at e₃
  let U := K a A
  let W := K a B
  let X := K a U
  let Y := K a W
  have g : pair f X Y = 0 := by
    have x : br X (mult f) = 0 := hA a a f
    have y : br Y (mult f) = 0 := hB a a f
    rw [pair,K,jacobi,x,y,left_zero,right_zero,add_zero]
  have j : pair f X W + pair f U Y = 0 := by
    have d : (pair f X W + pair f U Y) + (pair f X W + pair f U Y) +
        (pair f X W + pair f U Y) = 0 := by
      unfold X Y U W
      rw [← e₃]
      abel
    calc
      _ = (1/3:ℂ) • ((pair f X W + pair f U Y) + (pair f X W + pair f U Y) +
        (pair f X W + pair f U Y)) := by module
      _ = 0 := by rw [d,smul_zero]
  change pair f (A + z • U + (z^2/2) • X) (B + z • W + (z^2/2) • Y) = pair f A B
  calc
    _ = pair f A B + z • (pair f U B + pair f A W) +
        (z^2/2) • ((pair f X B + pair f U W) + (pair f U W + pair f A Y)) +
        (z^3/2) • (pair f X W + pair f U Y) + (z^4/4) • pair f X Y := by
      simp only [pair,K,left_add,right_add,left_smul,right_smul]
      module
    _ = _ := by
      change pair f U B + pair f A W = 0 at e₁
      change (pair f X B + pair f U W) + (pair f U W + pair f A Y) = 0 at e₂
      rw [e₁,e₂,j,g,smul_zero,smul_zero,smul_zero,smul_zero]
      abel

#print axioms tilt_double
end ADM.Quantum.Response.Antisym
