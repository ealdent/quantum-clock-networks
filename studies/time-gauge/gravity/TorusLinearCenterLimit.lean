import TorusLinearCenterJets

/-! # Arbitrary input and test directions at the isotropic center

The second derivatives of the pullbacks converge in operator norm. This step
does not require finite truncations to converge in the input supremum norm. -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open Filter
open LatticeCharge (Site idx)
open LatticeAtlas (coefficient)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1000000

variable {s c r : ℝ} (u : Atlas s c)

/-- The entire vertical differential vanishes, including tests with infinite support. -/
theorem Atlas.center_stationary (hr : Ball s u.t (r,0,0)) (q p : Coord) :
    fderiv ℝ u.H (r,0,0) (0,q,p) = 0 := by
  have hj := u.H_jets (isCompact_singleton (x := ((r,0,0) : State))) (by simpa)
  refine tendsto_nhds_unique (hj.direction (Set.mem_singleton _) (0,q,p)) ?_
  exact tendsto_const_nhds.congr fun S => (u.cutoff_center_ray hr S q p).1.symm

/-- Both slots are arbitrary bounded directions. -/
theorem Atlas.center_hessian_limit (hr : Ball s u.t (r,0,0)) (q p x y : Coord) :
    Tendsto (fun S => LinearCenter.cross r (projectCoord S q) (projectCoord S p)
      (projectCoord S x) (projectCoord S y)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,q,p) (0,x,y))) := by
  have hj := u.H_jets (isCompact_singleton (x := ((r,0,0) : State))) (by simpa)
  let w : Fin 2 → State := ![(0,q,p), (0,x,y)]
  let A := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => State) ℝ w
  have hl := (A.continuous.tendsto _).comp ((hj.every 2).point (Set.mem_singleton _))
  change Tendsto (fun S => iteratedFDeriv ℝ 2 (u.H ∘ cutoff S) (r,0,0) w)
    atTop (𝓝 (iteratedFDeriv ℝ 2 u.H (r,0,0) w)) at hl
  simpa only [iteratedFDeriv_two_apply, w, Matrix.cons_val_zero, Matrix.cons_val_one,
    u.cutoff_center_hessian hr] using hl

namespace LinearCenter

/-- Contribution of both physical quadratures at a fixed polarized lattice site. -/
def siteTerm (r : ℝ) (q p x y : Coord) (i : Site) : ℝ :=
  ∑ k : Fin 2,
    (2 * Real.exp (-3*r) * coefficient p.2 (idx i k) * coefficient y.2 (idx i k) +
      Real.exp r / 2 * TensorForm.K (idx i k)^2 *
        coefficient q.2 (idx i k) * coefficient x.2 (idx i k))

theorem cross_project (r : ℝ) (q p x y : Coord) (S : Finset Site) :
    cross r (projectCoord S q) (projectCoord S p) (projectCoord S x) (projectCoord S y) =
      (∑ i ∈ S, siteTerm r q p x y i) + 2 * Real.exp (-3*r) * ∑ g, p.1 g * y.1 g := by
  rw [cross, LatticeChart.crossEnergy, ← Finset.sum_attach S, Finset.attach_eq_univ]
  refine congrArg (· + 2 * Real.exp (-3*r) * ∑ g, p.1 g * y.1 g)
    (Finset.sum_congr rfl fun i _ => ?_)
  unfold siteTerm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [kinetic_scale, TensorForm.K, LatticeTT.freq_sq, div_mul_eq_mul_div (Real.exp r) 2]
  rfl

end LinearCenter

/-- Unconditional wave series for the Hessian after subtracting the shear block. -/
theorem Atlas.center_hessian_series (hr : Ball s u.t (r,0,0)) (q p x y : Coord) :
    HasSum (LinearCenter.siteTerm r q p x y)
      (fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,q,p) (0,x,y) -
        2 * Real.exp (-3*r) * ∑ g, p.1 g * y.1 g) := by
  refine ((u.center_hessian_limit hr q p x y).sub_const
    (2 * Real.exp (-3*r) * ∑ g, p.1 g * y.1 g)).congr fun S => ?_
  rw [LinearCenter.cross_project, add_sub_cancel_right]

/-- The tested velocity and force have a joint response for arbitrary bounded tests. -/
theorem Atlas.linear_response (hr : Ball s u.t (r,0,0)) (q p x y : Coord) :
    HasDerivAt (fun t : ℝ => u.velocity (r,t • q,t • p) y - u.force (r,t • q,t • p) x)
      ((-4/c) * ((∑' i, LinearCenter.siteTerm r q p x y i) +
        2 * Real.exp (-3*r) * ∑ g, p.1 g * y.1 g)) 0 := by
  rw [(u.center_hessian_series hr q p x y).tsum_eq, sub_add_cancel]
  refine ((LinearCenter.tested_deriv (u.analytic_H hr).contDiffAt q p (0,x,y)).const_mul
    (-4/c)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  have he : ((0,x,y) : State) = (0,x,0) + (0,0,y) := by simp [Prod.mk_add_mk]
  dsimp only
  rw [Atlas.velocity, Atlas.force, he, map_add]
  ring

#print axioms Atlas.center_stationary
#print axioms Atlas.center_hessian_limit
#print axioms Atlas.center_hessian_series
#print axioms Atlas.linear_response
end ADM.Quantum.TorusAtlas
