import Formal.ClockPhaseCircleRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Elementary bounds on sin x − x cos x give the sharp leading correction to the limiting chord average.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PhaseCircle
open Readout Resonance Register Offset Apparatus Grouped

open Real
open BandClock (node tick)
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J]
variable {w a : I → ℝ} {z : ℝ} {m n k : ℕ} {x u t : ℝ}
variable {v b : J → ℝ}
open Filter Topology


def remainder (x : ℝ) := sin x - x*cos x

theorem rem_deriv (x : ℝ) : HasDerivAt remainder (x*sin x) x := by
  have e := (hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))
  convert e using 1
  ring

theorem from_zero {F f : ℝ → ℝ} (e : F 0 = 0) (h : ∀ x, HasDerivAt F (f x) x)
    (q : ∀ x, 0 < x → x < π/2 → 0 ≤ f x)
    (a : 0 ≤ x) (b : x ≤ π/2) : 0 ≤ F x := by
  have t : MonotoneOn F (Set.Icc 0 (π/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    exact q u hu.1 hu.2
  exact e ▸ t ⟨le_rfl,a.trans b⟩ ⟨a,b⟩ a

theorem first_order (a : 0 ≤ x) (b : x ≤ π/2) : 0 ≤ remainder x := by
  apply from_zero (by simp [remainder]) rem_deriv _ a b
  exact fun y i j => mul_nonneg i.le (sin_nonneg_of_nonneg_of_le_pi i.le
    (by linarith only [j,pi_pos]))

theorem tight_lower (a : 0 ≤ x) (b : x ≤ π/2) :
    x^2/3*sin x ≤ remainder x := by
  have h (y : ℝ) : HasDerivAt (fun t => remainder t - t^2/3*sin t)
      (y/3*remainder y) y := by
    convert (rem_deriv y).sub ((((hasDerivAt_id' y).pow 2).div_const 3).mul (hasDerivAt_sin y)) using 1
    simp only [remainder,Pi.pow_apply];ring
  have r := from_zero (by simp [remainder]) h (fun y i j =>
    mul_nonneg (by positivity) (first_order i.le j.le)) a b
  exact sub_nonneg.mp r

theorem tight_upper (a : 0 ≤ x) (b : x ≤ π/2) :
    remainder x ≤ x^3/3 := by
  have h (y : ℝ) : HasDerivAt (fun t => t^3/3-remainder t)
      (y*(y-sin y)) y := by
    convert (((hasDerivAt_id' y).pow 3).div_const 3).sub (rem_deriv y) using 1
    ring
  have r := from_zero (by simp [remainder]) h (fun _ i _ =>
    mul_nonneg i.le (sub_nonneg.mpr (sin_le i.le))) a b
  exact sub_nonneg.mp r

end ClockNetwork.PhaseCircle
