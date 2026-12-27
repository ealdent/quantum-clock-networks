import Frontiers.path_capacity.extensions.PathDecision

/-! A purification moving under the signal Hamiltonian gives the same overlap as a pure clock with the same energy populations. The mixed state can move less. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

theorem phase_unit (x : ℝ) : star (wave x)*wave x = 1 :=
  (wave_difference x x).trans (by simp [wave])

theorem turn_real (z : ℂ) : (wave z.arg * z).re = ‖z‖ := by
  have h : ↑‖z‖ * wave (-z.arg) = z := by
    simp [wave]
  calc
    _ = (wave z.arg * (↑‖z‖ * wave (-z.arg))).re := by rw [h]
    _ = _ := by
      rw [wave_neg,mul_left_comm,mul_comm (wave _),phase_unit,mul_one,Complex.ofReal_re]

theorem modulus [NeZero d] (X Y : CMat (Fin d)) :
    ‖(Xᴴ*Y).trace‖ ≤ root (X*Xᴴ) (Y*Yᴴ) := by
  let a := (Xᴴ*Y).trace.arg
  have h := overlap_le X (wave a • Y)
  have v : (wave a • Y) * (wave a • Y)ᴴ = Y * Yᴴ := by
    rw [conjTranspose_smul,mul_smul_comm,smul_mul_assoc,smul_smul,phase_unit,one_smul]
  rw [v,mul_smul_comm,trace_smul,smul_eq_mul] at h
  rw [← turn_real (Xᴴ*Y).trace]
  exact h

namespace Orbit
variable {C : Clock d} (R : Orbit C)

def lift (t : Interval) := C.propagator t.val * CFC.sqrt R.init

theorem recover (t) : R.lift t * (R.lift t)ᴴ = R.state t := by
  rw [lift,state,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ (CFC.sqrt _),
    PathMoments.square R.ps]

theorem overlap (x y) :
    ((R.lift x)ᴴ * R.lift y).trace = C.amplitude (y.val-x.val) := by
  rw [trace_mul_comm,lift,lift,conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (CFC.sqrt _),PathMoments.square R.ps]
  simp only [Clock.amplitude,Clock.propagator,trace,diag_apply,diagonal_conjTranspose,
    mul_diagonal,diagonal_mul,Pi.star_apply,R.diag,mul_sub,← wave_difference]
  apply sum_congr rfl
  intro i _
  ring

theorem turn_le [NeZero d] (x y) :
    turn (R.state x) (R.state y) ≤ C.distance (y.val-x.val) := by
  have h := modulus (R.lift x) (R.lift y)
  rw [R.overlap,R.recover,R.recover] at h
  exact antitone_arccos h

end Orbit

end
end DateBit
