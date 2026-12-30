import LatticeChartLinearScalar

/-! # The actual second derivative on a TT direction -/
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


theorem ray_deriv (r : ℝ) (x p : Coord S) (t : ℝ) :
    HasDerivAt (ray r x p) (0,x,p) t := by
  simpa only [one_smul] using (hasDerivAt_const t r).prodMk
    (((hasDerivAt_id' t).smul_const x).prodMk ((hasDerivAt_id' t).smul_const p))

theorem Chart.deriv_ray (r : ℝ) (x p : Coord S) {t : ℝ} (h : Inside s u.t (ray r x p t)) :
    HasDerivAt (fun a => u.H (ray r x p a))
      (fderiv ℝ u.H (ray r x p t) (0,x,p)) t :=
  ((u.analytic_at h).differentiableAt.hasFDerivAt).comp_hasDerivAt t (ray_deriv r x p t)

theorem Chart.stationary_vertical (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    fderiv ℝ u.H (r,0,0) (0,x,p) = 0 := by
  have e := u.deriv_ray r x p (t := 0) (by rw [ray_zero]; exact h)
  rw [ray_zero] at e
  have hs : HasDerivAt (fun t : ℝ => t^2 * u.factor r x p t) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).mul (u.factor_derivative h x p)
  exact e.unique (hs.congr_of_eventuallyEq (u.factorization h x p))

theorem Chart.smooth_H {d : Input S} (h : Inside s u.t d) :
    ContDiffAt ℝ ∞ u.H d := (u.analytic_at h).contDiffAt

theorem Chart.hessian_ray (h : Inside s u.t ((r,0,0) : Input S)) (x p : Coord S) :
    fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,x,p) (0,x,p) =
      2 * quadratic r (field x) (field p) := by
  let v : Input S := (0,x,p)
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ u.H) (r,0,0) := (u.smooth_H h).fderiv_right (by simp)
  have hh := (hD.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (ray_deriv r x p 0) (ray_zero r x p).symm
  have hh' : HasDerivAt (fun a => fderiv ℝ u.H (ray r x p a) v)
      (fderiv ℝ (fderiv ℝ u.H) (r,0,0) v v) 0 := by
    simpa only [Function.comp_def,map_zero,add_zero] using
      hh.clm_apply (hasDerivAt_const (0:ℝ) v)
  have he : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun a => u.H (ray r x p a))
      (fderiv ℝ u.H (ray r x p t) v) t :=
    (h.ray x p).mono fun _ ht => u.deriv_ray r x p ht
  have hs := second_limit (by rw [ray_zero,u.zero_H h])
    (by rw [ray_zero]; exact u.stationary_vertical h x p) he hh'
  have hr := tendsto_nhds_unique hs (u.quadratic_limit h x p)
  rw [← hr]
  change _ = 2 * (fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,x,p) (0,x,p) / 2)
  ring

#print axioms Chart.hessian_ray
end ADM.Quantum.LatticeChart
