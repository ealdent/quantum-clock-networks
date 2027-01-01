import TorusAtlasForce
import TorusLinearCenterLimit

/-! # Linear Hamilton equations at any isotropic center in the torus atlas

The test directions have unit physical amplitude. The incoming wave
directions are arbitrary bounded sequences and use their physical coefficients.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open Filter
open LatticeCharge (Site idx)
open scoped Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000

variable {s c r : ℝ}

theorem Atlas.origin_velocity (u : Atlas s c) (hr : Ball s u.t (r,0,0)) (p : Coord) :
    u.velocity (r,0,0) p = 0 := by
  rw [Atlas.velocity, u.center_stationary hr, mul_zero]

theorem Atlas.origin_force (u : Atlas s c) (hr : Ball s u.t (r,0,0)) (p : Coord) :
    u.force (r,0,0) p = 0 := by
  rw [Atlas.force, u.center_stationary hr, mul_zero]

/-- A unit test stabilizes once the finite set contains its site. -/
private theorem stable_deriv (u : Atlas s c) (hr : Ball s u.t (r,0,0))
    (q p x y : Coord) (a : ℝ)
    (he : ∀ᶠ S in atTop, LinearCenter.cross r (projectCoord S q) (projectCoord S p)
      (projectCoord S x) (projectCoord S y) = a) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u.H (r,t • q,t • p) (0,x,y)) a 0 := by
  have h : fderiv ℝ (fderiv ℝ u.H) (r,0,0) (0,q,p) (0,x,y) = a := by
    refine tendsto_nhds_unique (u.center_hessian_limit hr q p x y) ?_
    exact tendsto_const_nhds.congr' (he.mono fun _ e => e.symm)
  rw [← h]
  exact LinearCenter.tested_deriv (u.analytic_H hr).contDiffAt q p (0,x,y)

theorem Atlas.linear_velocity_wave (u : Atlas s c) (hr : Ball s u.t (r,0,0))
    (q p : Coord) (i : Site) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => u.velocity (r,t • q,t • p) (wave i k))
      ((-4/c) * (2 * Real.exp (-3*r)) * LatticeAtlas.coefficient p.2 (idx i k)) 0 := by
  rw [mul_assoc (-4/c)]
  refine (stable_deriv u hr q p 0 (wave i k) _ ?_).const_mul (-4/c)
  filter_upwards [eventually_ge_atTop ({i} : Finset Site)] with S hS
  rw [map_zero]
  exact LinearCenter.wave_momentum r q p (hS (Finset.mem_singleton_self i)) k

theorem Atlas.linear_force_wave (u : Atlas s c) (hr : Ball s u.t (r,0,0))
    (q p : Coord) (i : Site) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => u.force (r,t • q,t • p) (wave i k))
      ((-4/c) * (-(Real.exp r / 2) * TensorForm.K (idx i k)^2) *
        LatticeAtlas.coefficient q.2 (idx i k)) 0 := by
  rw [neg_mul, mul_neg, ← neg_mul, mul_assoc (-(-4/c))]
  refine (stable_deriv u hr q p (wave i k) 0 _ ?_).const_mul (-(-4/c))
  filter_upwards [eventually_ge_atTop ({i} : Finset Site)] with S hS
  rw [map_zero]
  exact LinearCenter.wave_position r q p (hS (Finset.mem_singleton_self i)) k

theorem Atlas.linear_velocity_shear (u : Atlas s c) (hr : Ball s u.t (r,0,0))
    (q p : Coord) (g : Fin 5) :
    HasDerivAt (fun t : ℝ => u.velocity (r,t • q,t • p) (shearUnit g))
      ((-4/c) * (2 * Real.exp (-3*r)) * p.1 g) 0 := by
  rw [mul_assoc (-4/c)]
  refine (stable_deriv u hr q p 0 (shearUnit g) _ ?_).const_mul (-4/c)
  filter_upwards with S
  rw [map_zero]
  exact LinearCenter.shear_momentum r q p S g

theorem Atlas.linear_force_shear (u : Atlas s c) (hr : Ball s u.t (r,0,0))
    (q p : Coord) (g : Fin 5) :
    HasDerivAt (fun t : ℝ => u.force (r,t • q,t • p) (shearUnit g)) 0 0 := by
  have h := stable_deriv u hr q p (shearUnit g) 0 0 (by
    filter_upwards with S
    rw [map_zero]
    exact LinearCenter.shear_position r q p S g)
  simpa only [Atlas.force, mul_zero] using h.const_mul (-(-4/c))

#print axioms Atlas.origin_velocity
#print axioms Atlas.origin_force
#print axioms Atlas.linear_velocity_wave
#print axioms Atlas.linear_force_wave
#print axioms Atlas.linear_velocity_shear
#print axioms Atlas.linear_force_shear
end ADM.Quantum.TorusAtlas
