import LatticeChartLinearHessian

/-! # Scale derivatives and Hamilton's partial derivatives at homogeneous data -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open Contact
open ShapeTime (joint)
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {s c r : ℝ} (u : Chart S s c)


def line (d w : Input S) (t : ℝ) := d + t • w

theorem has_line (d w : Input S) : HasDerivAt (line d w) w 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add d

@[simp] theorem line_zero (d w : Input S) : line d w 0 = d := by simp [line]

theorem Chart.slope_partial (h : Inside s u.t ((r,0,0) : Input S)) (w v : Input S) :
    HasDerivAt (fun a => fderiv ℝ u.H (line (r,0,0) w a) v)
      (fderiv ℝ (fderiv ℝ u.H) (r,0,0) w v) 0 := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ u.H) (r,0,0) := (u.smooth_H h).fderiv_right (by simp)
  have hh := (hD.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (has_line (r,0,0) w) (line_zero _ _).symm
  simpa only [Function.comp_def,map_zero,add_zero] using hh.clm_apply (hasDerivAt_const (0:ℝ) v)

theorem Chart.mixed_zero (h : Inside s u.t ((r,0,0) : Input S)) (a : ℝ) (x p : Coord S) :
    fderiv ℝ (fderiv ℝ u.H) (r,0,0) (a,0,0) (0,x,p) = 0 := by
  have hm := (has_line ((r,0,0) : Input S) (a,0,0)).continuousAt.tendsto
  rw [line_zero] at hm
  apply (u.slope_partial h (a,0,0) (0,x,p)).unique
  refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [hm.eventually h.nhds] with t ht
  have e : line ((r,0,0) : Input S) (a,0,0) t = (r + t*a,0,0) := by
    ext <;> simp [line]
  rw [e] at ht ⊢
  exact u.stationary_vertical ht x p

theorem Chart.hessian_vertical (h : Inside s u.t ((r,0,0) : Input S))
    (w : Input S) (x p : Coord S) :
    fderiv ℝ (fderiv ℝ u.H) (r,0,0) w (0,x,p) = crossEnergy r w.2.1 w.2.2 x p := by
  rcases w with ⟨a,y,q⟩
  have e : ((a,y,q) : Input S) = (a,0,0)+(0,y,q) := by ext <;> simp
  change _ = crossEnergy r y q x p
  rw [e,map_add,ContinuousLinearMap.add_apply,u.mixed_zero h,zero_add]
  exact u.hessian h y q x p

theorem cross_x (r : ℝ) (x p : Coord S) (i : ↥S) (b : Fin 2) :
    crossEnergy r x p (unitCoord i b) 0 = Real.exp r * freqSq i.val.1.val / 2 * x i b := by
  classical
  simp [crossEnergy,unitCoord,mul_ite]

theorem cross_p (r : ℝ) (x p : Coord S) (i : ↥S) (b : Fin 2) :
    crossEnergy r x p 0 (unitCoord i b) = 2 * (Real.exp r ^ 3)⁻¹ * p i b := by
  classical
  simp [crossEnergy,unitCoord,mul_ite]

#print axioms Chart.hessian_vertical
end ADM.Quantum.LatticeChart
