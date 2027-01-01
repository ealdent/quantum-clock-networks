import TorusOrbitEnergyStatic
import TorusComplement
import TorusRicciForce

/-! # Exact static anisotropic data in the nonlinear Einstein atlas -/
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

abbrev center (u : Atlas s c) (e : Hom) (r : ℝ) := u.core (staticState r e)

variable (hd : Ball s u.t (staticState r e))
include hd

theorem metric :
    (g (center u e r)).q = delta + TorusModuli.uniform e := by
  rw [center,u.metric,u.X_eq hd]
  simp [staticState,TorusAtlas.frame_apply]

theorem same {r' : ℝ} (hd' : Ball s u.t (staticState r' e)) :
    center u e r = center u e r' := by
  apply Subtype.ext
  rw [← data_eq (center u e r),← data_eq (center u e r'),metric hd,metric hd',center,
    center,u.phi,u.phi]

theorem constant (i j k : I) : chart.d k ((g (center u e r)).q i j) = 0 := by
  rw [metric hd,Pi.add_apply,Pi.add_apply,map_add,(TorusModuli.uniform_probe e).constant]
  simp [delta,apply_ite]

theorem flat_ric : (g (center u e r)).ric = 0 := by
  have he := TorusAtlas.Homogeneous.Einstein.spatial_flat (z:=center u e r) (fun v => by
    rw [metric hd,LatticeChart.shifted_add,LatticeChart.shifted_delta,
      TorusAtlas.Homogeneous.uniform_shift])
  rw [Metric.ric,he,pair_zero]

theorem momentum_zero : u.P (staticState r e) = 0 := by
  have hk : u.K (staticState r e) = 0 := by rw [u.K_eq hd]; exact map_zero frame
  have hb : Mcost (fun _ : ℝ => (0 : Tensor R)) (2*u.M) :=
    Mcost.zero.mono (u.small (staticState r e)).nonneg
  have he := u.unique_projected hd Complement.zero hb (by
    rw [hk,smul_zero,zero_add,scalarEq,kin_zero_left,flat_ric hd,pair_zero]
    simp) (by
    intro j
    rw [hk,smul_zero,zero_add]
    simp [vectorEq,LatticeExact.center,flux])
  rw [TorusAtlas.Atlas.P,hk,smul_zero,zero_add,← he]

theorem energy_zero : u.H (staticState r e) = 0 := by
  rw [u.scale_law,TorusAtlas.Atlas.scaleMomentum,momentum_zero hd,zero_pair,map_zero,mul_zero,mul_zero]

#print axioms metric
#print axioms same
#print axioms constant
#print axioms flat_ric
#print axioms momentum_zero
#print axioms energy_zero

end ADM.Quantum.Osgood.Static
