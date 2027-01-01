import TorusMetricLine

/-! # The full metric velocity pairs against the entire constraint chart -/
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

theorem Gauge.fixed_metric (hd : Ball s u.t d) (x p : Coord) :
    ∀ᶠ t in 𝓝 (0:ℝ), avg (pair (u.P (line d x p t)) (b.metric d)) =
      (avg (pair (frame d.2.2) (b.speed d)) + t * avg (pair (frame p) (b.speed d))) -
      (-4/c) * u.H (line d x p t) -
      2*t * (coordPair d.2.2 x + t * coordPair p x) := by
  filter_upwards [line_inside u hd x p,metric_line u hd x p] with t ht hq
  have h := scale_pairing u (line d x p t)
  rw [hq,pair_rate,pair_add,pair_rate _ _ t,map_smul,map_add,map_smul,
    smul_eq_mul,smul_eq_mul] at h
  have hp := average_free u ht (frame_free x)
  rw [line_scale,slope,frame_pair,frame_pair] at hp
  have hv := average_free u ht (b.isFree hd)
  rw [line_scale,slope] at hv
  rw [b.advance,pair_add,map_add,hv,pair_rate,map_smul,smul_eq_mul]
  rw [hp] at h
  linarith only [h]

theorem Gauge.pairing_derivative (hd : Ball s u.t d) (x p : Coord) :
    HasDerivAt (fun t : ℝ => avg (pair (u.P (line d x p t)) (b.metric d)))
      (avg (pair (frame p) (b.speed d)) - (-4/c)*fderiv ℝ u.H d (0,x,p)
        - 2 * coordPair d.2.2 x) 0 := by
  have h := ((u.analytic_H hd).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_deriv (d:=d) x p) (line_zero x p).symm)
  have hi := hasDerivAt_id' (0:ℝ)
  have hs := (hi.mul_const (avg (pair (frame p) (b.speed d)))).const_add
    (avg (pair (frame d.2.2) (b.speed d)))
  have hx := (hi.mul_const (coordPair p x)).const_add (coordPair d.2.2 x)
  have e := (hs.sub (h.const_mul (-4/c))).sub ((hi.const_mul 2).mul hx)
  refine HasDerivAt.congr_of_eventuallyEq ?_ (b.fixed_metric hd x p)
  simpa only [one_mul,mul_one,mul_zero,zero_mul,zero_add,add_zero] using e

#print axioms Gauge.fixed_metric
#print axioms Gauge.pairing_derivative

end ADM.Quantum.TorusAtlas
