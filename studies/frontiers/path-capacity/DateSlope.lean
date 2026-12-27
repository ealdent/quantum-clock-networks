import Frontiers.path_capacity.extensions.GapProbe
import Frontiers.path_capacity.extensions.ClockVariation

/-! The scaled symmetric difference converges to π times the original observable on every gap that can carry the answer. Only the real sine limit is needed. -/
namespace DateBit
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

open SignalRead

open Filter Topology

theorem sine (x : ℝ) :
    wave (-x) - wave x = 2*Complex.I*(sin x:ℂ) := by
  have h (y) : (wave y).im = -sin y := (Complex.exp_ofReal_mul_I_im _).trans (sin_neg _)
  apply Complex.ext <;> simp [-Complex.ofReal_sin,wave_re,h,Complex.mul_re,Complex.mul_im]
  ring

variable (C : Clock d) (A : CMat (Fin d))

theorem difference_cell (n : ℕ) (i j) :
    let x := C.energy i-C.energy j
    span C (half n) (probe C A) i j =
      ((sin ((x/2)/n) : ℂ) * (2*(taper x:ℂ))) * A i j := by
  intro x
  rw [span,Matrix.sub_apply,evolve_cell,evolve_cell,← mul_sub,mul_neg,sine]
  have m : x*half n = (x/2)/n := by unfold half; ring
  change probe C A i j * (2*Complex.I*(sin (x*half n):ℂ)) = _
  rw [m,probe,Matrix.of_apply]
  unfold x
  linear_combination (-2*(taper (C.energy i-C.energy j):ℂ) * A i j *
    ↑(sin (((C.energy i-C.energy j)/2)/n)))*Complex.I_sq

theorem slope (i j) (h : π ≤ |C.energy i-C.energy j|) :
    Tendsto (fun n : ℕ => (n:ℂ) * span C (half n) (probe C A) i j) atTop
      (𝓝 ((π:ℂ)*A i j)) := by
  let x := C.energy i-C.energy j
  have m := ((sine_limit (x/2)).ofReal.mul_const (2*(taper x:ℂ))).mul_const (A i j)
  have k : ↑(x/2) * (2*(taper x:ℂ)) = (π:ℂ) := by
    rw [Complex.ofReal_div,Complex.ofReal_ofNat]
    have z : (x:ℂ)*taper x = (π:ℂ) := by exact_mod_cast invert h
    linear_combination z
  rw [k] at m
  refine m.congr' (Filter.Eventually.of_forall (fun n => ?_))
  simp only [difference_cell,x,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

end
end DateBit
