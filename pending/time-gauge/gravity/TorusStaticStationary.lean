import TorusStaticHessian

/-! # Stationarity in all five shear and every transverse direction -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

variable (hd : Ball s u.t (staticState r e))
include hd
theorem stationary : fderiv ℝ u.H (staticState r e) = 0 := by
  let d := staticState r e
  let v : TorusAtlas.State := (1,0,0)
  have ht : HasDerivAt (fun t : ℝ => d + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add d
  have he : d = d + (0:ℝ) • v := by simp
  have h := (u.analytic_H hd).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht he
  have h1 : fderiv ℝ u.H d v = 0 := by
    apply h.unique
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    have hv := ht.continuousAt.tendsto
    rw [← he] at hv
    filter_upwards [hv.eventually hd.nhds] with t ht'
    have hx : d + t • v = staticState (r+t) e := by simp [d,v,staticState]
    change u.H (d + t • v) = 0
    rw [hx] at ht' ⊢
    exact energy_zero ht'
  apply ContinuousLinearMap.ext
  rintro ⟨b,x,p⟩
  change fderiv ℝ u.H d (b,x,p) = 0
  have eq : ((b,x,p) : TorusAtlas.State) = b • v + (0,x,p) := by simp [v]
  rw [eq,map_add,map_smul,h1,smul_zero,zero_add]
  exact (radial hd x p).1

#print axioms stationary

end ADM.Quantum.Osgood.Static
