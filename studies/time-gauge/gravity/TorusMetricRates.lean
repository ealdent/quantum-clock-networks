import TorusMetricHamilton

/-! # Exact smooth ADM representatives of both continuum covectors -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

theorem Gauge.velocity (hd : Ball s u.t d) (p : Coord) :
    avg (pair (frame p) (b.speed d)) = u.velocity d p := by
  have h := b.hamilton hd 0 p
  rw [← frame_pair,probe,map_zero,smul_zero,pair_zero,pair_zero,map_zero] at h
  simpa only [mul_zero,add_zero,sub_zero,Atlas.velocity] using h

theorem Gauge.force (hd : Ball s u.t d) (x : Coord) :
    avg (pair (b.momentum d) (probe d x)) + 2 * coordPair d.2.2 x = u.force d x := by
  have h := b.hamilton hd x 0
  rw [map_zero,zero_pair,map_zero] at h
  rw [Atlas.force]
  linarith only [h]

def Gauge.canonicalMomentum (d : State) : Tensor R :=
  Real.exp (2*d.1) • b.momentum d + (2:ℝ) • frame d.2.2

theorem Gauge.force_pair (hd : Ball s u.t d) (x : Coord) :
    avg (pair (b.canonicalMomentum d) (frame x)) = u.force d x := by
  rw [← b.force hd x,Gauge.canonicalMomentum,probe,add_pair,rate_pair,rate_pair,pair_rate,
    map_add,map_smul,map_smul,frame_pair]
  rfl

theorem Gauge.finite_velocity (hd : Ball s u.t d) (p : Coord) :
    Tendsto (fun S => TorusModuli.coordPair (u.flow S (project S d)).2.1 (projectCoord S p))
      atTop (𝓝 (avg (pair (frame p) (b.speed d)))) := by
  rw [b.velocity hd]
  exact u.velocity_limit hd p

theorem Gauge.finite_force (hd : Ball s u.t d) (x : Coord) :
    Tendsto (fun S => TorusModuli.coordPair (u.flow S (project S d)).2.2 (projectCoord S x))
      atTop (𝓝 (avg (pair (b.canonicalMomentum d) (frame x)))) := by
  rw [b.force_pair hd]
  exact u.force_limit hd x

#print axioms Gauge.velocity
#print axioms Gauge.force
#print axioms Gauge.force_pair
#print axioms Gauge.finite_velocity
#print axioms Gauge.finite_force

end ADM.Quantum.TorusAtlas
