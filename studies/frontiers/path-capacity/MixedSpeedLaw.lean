import Frontiers.path_capacity.extensions.MixedContrast

/-! The mixed qubit has exact Bures length |ΔE| times the modulus of its coherence. This proof uses finite partitions at every scale and includes the stationary and singular boundary cases. -/
namespace MixedDate
open RemoteTime PathClock PathMoments Matrix Finset SignalInfo MeasureTheory Real
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {C : Clock 2}

open SignalRead DateBit ChosenDate
open Filter Topology

variable (R : Orbit C)

theorem first (s : ℝ) : 0 ≤ R.step s := arccos_nonneg _
theorem last (s : ℝ) : R.step s ≤ π/2 := arccos_le_pi_div_two.mpr (root_ge _ _)

theorem sine (s : ℝ) :
    sin (R.step s) = radius R * |sin (frequency C * s)| := by
  have a := PathQubit.square_fidelity R.ps (state_pos C s R.ps)
  have b := PathQubit.square_fidelity R.ps R.ps
  have k : root R.init R.init = 1 := by
    have z := turn_self R.ps (tr R)
    rw [turn] at z
    rw [← Real.cos_arccos (by linarith [root_ge R.init R.init]) (root_le R.ps R.ps (tr R) (tr R)),
      z,Real.cos_zero]
  have t : PathQubit.height (evolve C s R.init) = PathQubit.height R.init := by
    rw [PathQubit.height,PathQubit.height,determinant]
  rw [t] at a
  rw [k] at b
  have w : 1 - root R.init (evolve C s R.init) ^ 2 =
      (radius R * sin (frequency C*s))^2 := by linarith only [a,b,contrast R s]
  rw [Orbit.step,turn,Real.sin_arccos,w,Real.sqrt_sq_eq_abs,abs_mul,
    abs_of_nonneg (show 0 ≤ radius R by unfold radius;positivity)]

theorem angle (s : ℝ) : R.step s = arcsin (radius R * |sin (frequency C * s)|) := by
  rw [← sine,Real.arcsin_sin (by linarith [first R s,pi_pos]) (last R s)]

theorem rate : linear_speed R.step (radius R * frequency C) := by
  have z : R.step 0 = 0 := by simp [angle]
  have t : Continuous R.step := by
    rw [show R.step = _ from (funext (angle R))]
    fun_prop
  apply speed_of_sine z t.continuousAt
  intro b hb
  have m := ((sine_limit (frequency C*b)).abs).const_mul (radius R)
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ frequency C from abs_nonneg _) hb),← mul_assoc] at m
  refine m.congr (fun n => ?_)
  simp only [sine,abs_mul,Nat.abs_cast,mul_div_assoc]
  ring

theorem motion (L : ℝ) : R.path.budget L ↔ radius R * frequency C ≤ L :=
  orbit_length R.path (fun a b => R.elapsed a.val b.val) (rate R)
    (by unfold radius frequency;positivity) L

end
end MixedDate
