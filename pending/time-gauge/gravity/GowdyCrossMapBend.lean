import GowdyCrossDualBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The nonlinear field obtained from a polarized Gowdy scalar

The time and space derivatives follow from the same scalar chain rule.
The hyperbolic identity ties the second derivative to the orbit weight.
-/
noncomputable section
namespace ADM.Gowdy.Cross
open Real Filter
open scoped Topology
set_option maxHeartbeats 760000
set_option maxRecDepth 2600

variable {f ψ γ : Field} {p : ℝ × ℝ}

def bend (f : Field) : Field := fun p => -log (cosh (f p))

theorem smooth_bend (hf : Smooth2 f) : Smooth2 (bend f) :=
  (hf.cosh.log fun _ _ => (cosh_pos _).ne').neg

theorem periodic_bend (hf : Periodic f) : Periodic (bend f) := by
  intro t ht x
  simp only [bend, hf t ht x]

private theorem log_deriv {u : ℝ → ℝ} {a t : ℝ} (hu : HasDerivAt u a t) :
    HasDerivAt (fun s => -log (cosh (u s))) (-tanh (u t) * a) t := by
  have he : -tanh (u t) * a = -(sinh (u t) * a / cosh (u t)) := by
    rw [tanh_eq_sinh_div_cosh]
    ring
  rw [he]
  exact (hu.cosh.log (cosh_pos _).ne').neg

private theorem tanh_deriv {u : ℝ → ℝ} {a t : ℝ} (hu : HasDerivAt u a t) :
    HasDerivAt (fun s => tanh (u s)) ((1 - tanh (u t)^2) * a) t := by
  have hc := (cosh_pos (u t)).ne'
  have he : (1 - tanh (u t)^2) * a =
      (cosh (u t) * a * cosh (u t) - sinh (u t) * (sinh (u t) * a)) / cosh (u t)^2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
  rw [he]
  simp_rw [tanh_eq_sinh_div_cosh]
  exact hu.sinh.div hu.cosh hc

theorem dt_bend (hf : Smooth2 f) (hp : 0 < p.1) :
    dt (bend f) p = -tanh (f p) * dt f p :=
  (log_deriv (hf.regular.t p hp)).deriv

theorem dx_bend (hf : Smooth2 f) (hp : 0 < p.1) :
    dx (bend f) p = -tanh (f p) * dx f p :=
  (log_deriv (hf.regular.x p hp)).deriv

theorem dt_dt_bend (hf : Smooth2 f) (hp : 0 < p.1) :
    dt (dt (bend f)) p =
      -(1 - tanh (f p)^2) * dt f p ^ 2 - tanh (f p) * dt (dt f) p := by
  have ht := ((tanh_deriv (hf.regular.t p hp)).neg.mul (hf.regular.tt p hp))
  have h : HasDerivAt (fun s => dt (bend f) (s,p.2))
      (-((1 - tanh (f p)^2) * dt f p) * dt f p + -tanh (f p) * dt (dt f) p) p.1 := by
    apply ht.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with s hs
    exact dt_bend hf (p := (s,p.2)) hs
  rw [dt, h.deriv]
  ring

theorem dx_dx_bend (hf : Smooth2 f) (hp : 0 < p.1) :
    dx (dx (bend f)) p =
      -(1 - tanh (f p)^2) * dx f p ^ 2 - tanh (f p) * dx (dx f) p := by
  have hx := ((tanh_deriv (hf.regular.x p hp)).neg.mul (hf.regular.xx p hp))
  have h : HasDerivAt (fun y => dx (bend f) (p.1,y))
      (-((1 - tanh (f p)^2) * dx f p) * dx f p + -tanh (f p) * dx (dx f) p) p.2 := by
    exact hx.congr_of_eventuallyEq (Eventually.of_forall fun y => dx_bend hf (p := (p.1,y)) hp)
  rw [dx, h.deriv]
  ring

theorem wave_bend (hf : Smooth2 f) (hp : 0 < p.1) :
    wave (bend f) p =
      -tanh (f p) * wave f p - (1 - tanh (f p)^2) * (dt f p ^ 2 - dx f p ^ 2) := by
  rw [wave, dt_dt_bend hf hp, dx_dx_bend hf hp, dt_bend hf hp, wave]
  ring

theorem weight_bend (f : Field) (p : ℝ × ℝ) :
    weight (bend f) p = (1 - tanh (f p)^2) / p.1^2 := by
  rw [weight, bend, two_mul, exp_add, exp_neg, exp_log (cosh_pos _), tanh_eq_sinh_div_cosh]
  congr 1
  have hc := (cosh_pos (f p)).ne'
  field_simp
  exact (cosh_sq_sub_sinh_sq (f p)).symm

#print axioms bend
#print axioms smooth_bend
#print axioms periodic_bend
#print axioms dt_bend
#print axioms dx_bend
#print axioms dt_dt_bend
#print axioms dx_dx_bend
#print axioms wave_bend
#print axioms weight_bend

end ADM.Gowdy.Cross
