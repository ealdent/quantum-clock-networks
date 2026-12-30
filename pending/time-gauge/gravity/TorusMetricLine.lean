import TorusMetricMotion

/-! # Position, momentum and scale pairings for arbitrary smooth TT fields -/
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

variable {s c : ℝ} {d : State} (u : Atlas s c)

def line (d : State) (x p : Coord) (t : ℝ) : State := d + t • ((0,x,p) : State)

@[simp] theorem line_zero (x p : Coord) : line d x p 0 = d := by simp [line]
@[simp] theorem line_scale (x p : Coord) (t : ℝ) : (line d x p t).1 = d.1 := by simp [line]

theorem line_deriv (x p : Coord) : HasDerivAt (line d x p) (0,x,p) 0 := by
  simpa only [one_smul] using
    ((hasDerivAt_id' (0:ℝ)).smul_const ((0,x,p) : State)).const_add d

theorem line_inside (hd : Ball s u.t d) (x p : Coord) :
    ∀ᶠ t in 𝓝 (0:ℝ), Ball s u.t (line d x p t) :=
  (line_deriv (d:=d) x p).continuousAt.eventually (by simpa using hd.nhds)

theorem metric_line (hd : Ball s u.t d) (x p : Coord) :
    ∀ᶠ t in 𝓝 (0:ℝ), u.q (line d x p t) =
      u.q d + t • (Real.exp (2*d.1) • frame x) := by
  filter_upwards [line_inside u hd x p] with t ht
  rw [u.decoded_metric ht,line_scale,u.decoded_metric hd]
  simp only [line,Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,
    map_add frame,map_smul frame,← add_assoc,smul_add,smul_comm t (Real.exp _)]


theorem average_free (hd : Ball s u.t d) {A : Tensor R} (ha : Free A) :
    avg (pair (u.P d) (Real.exp (2*d.1) • A)) =
    avg (pair (frame d.2.2) A) := by
  have hz : avg (pair (u.Z d) A) = 0 := by
    rw [pair_comm]
    exact (u.complement d).cut _ ha.sym ha.trace ha.div
  rw [pair_rate,u.decoded_momentum hd,add_pair,rate_pair,map_smul,map_add,hz,add_zero,
    map_smul,smul_eq_mul,smul_eq_mul,Real.exp_neg]
  field_simp

theorem scale_pairing (d : State) :
    avg (pair (u.P d) ((2:ℝ) • u.q d)) = -(-4/c) * u.H d := by
  rw [pair_rate,map_smul,smul_eq_mul,u.scale_law,Atlas.scaleMomentum,HJ.Flow.hubble]
  have h := u.branch
  field_simp

theorem slope (x p : Coord) (A : Tensor R) (t : ℝ) :
    avg (pair (frame (line d x p t).2.2) A) = avg (pair (frame d.2.2) A)
      + t * avg (pair (frame p) A) := by
  change avg (pair (frame (d.2.2 + t • p)) A) = _
  rw [map_add frame,map_smul frame,add_pair,rate_pair,map_add,map_smul]
  rfl

#print axioms metric_line
#print axioms average_free
#print axioms scale_pairing

end ADM.Quantum.TorusAtlas
