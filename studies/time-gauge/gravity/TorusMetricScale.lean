import TorusMetricNormal

/-! # Separate the contributions of volume, shifted momentum and shift -/
noncomputable section
namespace ADM.Quantum.TorusMetric
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart LatticeAtlas
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


theorem lower (v : R) (q P : Tensor R) :
    both (v • q) P = v • v • both q P := by
  simp only [both_act,transpose_scale,scale_act,act_scale]

theorem scaled_bend (r : ℝ) (z : Q) (P : Tensor R) :
    bend (HJ.rescale (2*r) z) P = size (2*r) • drift r z P := by
  have hs : size (-(3*r)) * size (2*r) = size (-r) := by rw [size_mul]; congr 1; ring
  simp only [drift,bend,scaled_w,normal,scaled_q,lower,scale_pair,T_scale]
  change _ = size (2*r) • size (-r) • _
  funext i j
  apply eval_ext
  intro x
  have e := congrArg (eval x) hs
  rw [map_mul] at e
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_sub,map_mul]
  rw [← e]
  ring

theorem rescaled_motion (r : ℝ) (z : Q) (c : ℝ) (P : Tensor R) (hp : Sym P)
    (N : R) (X : Vec R) :
    motion (HJ.rescale (2*r) z) N X (initial (HJ.rescale (2*r) z) c P hp).P =
      Real.exp (2*r) • (N • ((-c/2:ℝ) • (g z).q + drift r z P) + lie chart X (g z).q) := by
  rw [shifted_velocity,scaled_q,scaled_bend,lie_size,T_scale (Real.exp (2*r))]
  funext i j
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,T_scaleR,size]
  ring

#print axioms scaled_bend
#print axioms rescaled_motion

end ADM.Quantum.TorusMetric
