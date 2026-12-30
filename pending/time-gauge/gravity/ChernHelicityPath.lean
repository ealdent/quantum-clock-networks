import ChernHelicityModes
import HJMovingLimit
import ShapeWitness

/-! The Hessian gives the actual second derivative along straight, admissible
metric lines, and the leading quadratic coefficient as a two-sided limit. -/
noncomputable section
namespace ADM.Quantum.Chern.Helicity
open TorusSpace Wheeler HJ ADM.Chern
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

/-- The base scalar vanishes and stays fixed. For small amplitude the metric
is exactly the flat metric plus the prescribed symmetric tensor. -/
theorem straight {h : Tensor R} (hs : Sym h) :
    ∀ᶠ t : ℝ in 𝓝 0, (region.move (flat 0) (pack (h,0)) t).val =
      (flat 0).val + t • pack (h,0) := by
  filter_upwards [region.near _ (flat 0).property (pack (h,0))] with t ht
  rw [Region.move,dif_pos ht]
  exact congrArg (fun w => (flat 0).val + t • w) (project_pack (h,0) hs)

def theta (v : Fields J) (t : ℝ) := (ofLabel label).val (region.move (flat 0) v t)

def slope (v : Fields J) (t : ℝ) :=
  pairing (momentumAt (region.move (flat 0) v t) (ofLabel label)) v

theorem theta_zero (v : Fields J) : theta v 0 = 0 := by
  rw [theta,Region.start,ofLabel_eval,value_label,origin_connection]
  simp [density,cyc,tr,diag,act,slice]

theorem slope_zero (v : Fields J) : slope v 0 = 0 := by
  rw [slope,Region.start,momentumAt_label]
  change pairing (region.mom (flat 0) label) v = 0
  rw [ShapeTime.flat_momentum,map_zero,LinearMap.zero_apply]

set_option maxRecDepth 4096 in
theorem theta_deriv (v : Fields J) :
    ∀ᶠ t in 𝓝 0, HasDerivAt (theta v) (slope v t) t :=
  HJ.line_derivative (ofLabel label) (flat 0) v

theorem slope_deriv (v : Fields J) : HasDerivAt (slope v) (hessian v) 0 := by
  have h := hessianAt_deriv (flat 0) (ofLabel label) v v
  rw [hessianAt_label] at h
  exact h

theorem theta_second (v : Fields J) : HasDerivAt (deriv (theta v)) (hessian v) 0 := by
  apply (slope_deriv v).congr_of_eventuallyEq
  exact (theta_deriv v).mono fun _ ht => ht.deriv

theorem theta_limit (v : Fields J) :
    Tendsto (fun t => theta v t / t^2) (𝓝[≠] 0) (𝓝 (hessian v / 2)) :=
  quadratic_limit (theta_deriv v) (slope_deriv v) (theta_zero v) (slope_zero v)

theorem circular_limit (k : ℕ) (e : ℝ) :
    Tendsto (fun t => theta (circular k e) t / t^2) (𝓝[≠] 0) (𝓝 ((k:ℝ)^3 * e)) := by
  have h := theta_limit (circular k e)
  rwa [hessian_circular,show 2 * (k:ℝ)^3 * e / 2 = (k:ℝ)^3 * e by ring] at h

#print axioms straight
#print axioms theta_second
#print axioms circular_limit
end ADM.Quantum.Chern.Helicity
