import GowdyCauchySymplectic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Spatial differentiation as the Hamiltonian vector of the circle momentum

The polarized momentum pairing is twice the spatial increment of the
mixed metric primitive. Its conservation follows from the existing jump law.
The initial and test data may carry arbitrary residual momentum.
-/
noncomputable section
namespace ADM.Gowdy.Cauchy.Data
open Set Real Filter Back
open scoped ContDiff Topology ENat
set_option maxHeartbeats 790000

variable {s t : ℝ} {d e d' : Data}

/-- Derivative of the circle momentum in the direction of a second datum. -/
def polar (d e : Data) : ℝ :=
  ∫ x in 0..2*π, d.p x * deriv e.g x + deriv d.g x * e.p x

theorem polar_trace {f g : Wave} (hd : Trace d t f.field) (he : Trace e t g.field)
    (ht : 0 < t) :
    polar d e = 2 * (f.mix g (1,2*π) - f.mix g (1,0)) := by
  have ha := f.mix_jump g ht 0
  rw [zero_add] at ha
  have hi : (∫ x in 0..2*π, f.spatial g (t,x)) = f.mix g (1,2*π) - f.mix g (1,0) := by
    rw [← ha]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f.mix g (t,x))
      (fun x _ => f.mix_x g (t,x) ht)
      ((space_cont (f.spatial_cont g) ht).intervalIntegrable _ _)
  rw [← hi, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [Wave.spatial, hd.dx_eq, he.dx_eq, ← (hd x).2, ← (he x).2]
  ring

theorem flow_polar (hd : d.Circle) (he : e.Circle) (hs : 0 < s) (ht : 0 < t) :
    polar (d.flow hs ht) (e.flow hs ht) = polar d e := by
  exact (polar_trace (f := toWave hd hs) (g := toWave he hs)
    (d.flow_trace hs ht) (e.flow_trace hs ht) ht).trans
    (polar_trace (f := toWave hd hs) (g := toWave he hs)
      (d.solution_initial hs) (e.solution_initial hs) hs).symm

theorem periodic_deriv {f : ℝ → ℝ} (h : Function.Periodic f (2*π)) :
    Function.Periodic (deriv f) (2*π) := by
  intro x
  have e : (fun t => f (t + 2*π)) = f := funext h
  rw [← fderiv_deriv, ← fderiv_comp_add_right, e, fderiv_deriv]

theorem circle_deriv (hd : d.Circle) (hg : deriv d.g = d'.g) (hp : deriv d.p = d'.p) :
    d'.Circle := by
  unfold Circle
  rw [← hg, ← hp]
  exact ⟨periodic_deriv hd.1, periodic_deriv hd.2⟩

theorem omega_deriv (hd : d.Circle) (he : e.Circle) (hg : deriv d.g = d'.g)
    (hp : deriv d.p = d'.p) : omega d' e = polar d e := by
  have h₁ := d.p1.continuous_deriv le_rfl
  have h₂ := e.g2.continuous_deriv (by norm_num)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 2*π) (u' := deriv d.p) (v' := deriv e.g)
    d.p1.continuous.continuousOn e.g2.continuous.continuousOn
    (fun x _ => (d.p1.differentiable le_rfl x).hasDerivAt)
    (fun x _ => (e.g2.differentiable (by norm_num) x).hasDerivAt)
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)
  have ed : d.p (2*π) = d.p 0 := by simpa using hd.2 0
  have ee : e.g (2*π) = e.g 0 := by simpa using he.1 0
  rw [ed, ee, sub_self, zero_sub] at hi
  have hj := (d.g2.continuous_deriv (by norm_num)).mul e.p1.continuous
  rw [omega, polar, ← hg, ← hp, intervalIntegral.integral_sub (hj.intervalIntegrable _ _)
      ((h₁.mul e.g2.continuous).intervalIntegrable _ _),
    intervalIntegral.integral_add ((d.p1.continuous.mul h₂).intervalIntegrable _ _) (hj.intervalIntegrable _ _), hi]
  ring

theorem flow_omega_deriv (hd : d.Circle) (hg : deriv d.g = d'.g) (hp : deriv d.p = d'.p)
    (hs : 0 < s) (ht : 0 < t) (he : e.Circle) :
    omega (d'.flow hs ht) e = polar (d.flow hs ht) e := by
  have hi := flow_circle he ht hs
  have hx := flow_omega (circle_deriv hd hg hp) hi hs ht
  rw [flow_inverse he, omega_deriv hd hi hg hp, ← flow_polar hd hi hs ht, flow_inverse he] at hx
  exact hx

#print axioms polar
#print axioms polar_trace
#print axioms flow_polar
#print axioms periodic_deriv
#print axioms circle_deriv
#print axioms omega_deriv
#print axioms flow_omega_deriv

end ADM.Gowdy.Cauchy.Data
