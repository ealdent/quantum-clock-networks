import TorusAtlasTesting
import TorusResponseField

/-! # Exact chart Hamilton equations as a limit against arbitrary tests
The momentum and position rates below are covectors on the input test
space. A vector in the same Banach space would need an additional bound.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
variable {s c t : ℝ} {d : State}

open TorusModuli (Input)
open TorusModuli.Response (canonicalField canonicalField_pair)
variable (u : Atlas s c)

def Atlas.velocity (d : State) (p : Coord) := (-4/c) * fderiv ℝ u.H d (0,0,p)
def Atlas.force (d : State) (x : Coord) := -(-4/c) * fderiv ℝ u.H d (0,x,0)

def Atlas.flow (S : Finset Site) (e : Input S) := canonicalField (-4/c) (u.finiteH S) e

theorem Atlas.flow_agrees {S : Finset Site} (v : TorusModuli.Chart S t c) {e : Input S}
    (hu : Ball s u.t (includeFinite S e)) (hv : TorusModuli.Inside t v.t e) :
    u.flow S e = canonicalField (-4/c) v.H e := by
  rw [Atlas.flow,canonicalField,canonicalField,u.finite_derivative v hu hv]

theorem Atlas.symplectic_limit (h : Ball s u.t d) (x p : Coord) :
    Tendsto (fun S =>
      TorusModuli.coordPair (projectCoord S p) (u.flow S (project S d)).2.1 -
      TorusModuli.coordPair (u.flow S (project S d)).2.2 (projectCoord S x)) atTop
      (𝓝 ((-4/c) * fderiv ℝ u.H d (0,x,p))) := by
  simp only [Atlas.flow,canonicalField_pair]
  exact (u.finite_test h (0,x,p)).const_mul _

theorem Atlas.velocity_limit (h : Ball s u.t d) (p : Coord) :
    Tendsto (fun S =>
      TorusModuli.coordPair (u.flow S (project S d)).2.1 (projectCoord S p)) atTop
      (𝓝 (u.velocity d p)) := by
  simp only [Atlas.flow,TorusModuli.Response.velocity_pair]
  have e (S : Finset Site) : project S (0,0,p) = (0,0,projectCoord S p) := by
    change ((0:ℝ),projectCoord S 0,projectCoord S p) = _
    rw [map_zero]
  simpa only [e,Atlas.velocity] using (u.finite_test h (0,0,p)).const_mul (-4/c)

theorem Atlas.force_limit (h : Ball s u.t d) (x : Coord) :
    Tendsto (fun S =>
      TorusModuli.coordPair (u.flow S (project S d)).2.2 (projectCoord S x)) atTop
      (𝓝 (u.force d x)) := by
  simp only [Atlas.flow,TorusModuli.Response.momentum_pair]
  have e (S : Finset Site) : project S (0,x,0) = (0,projectCoord S x,0) := by
    change ((0:ℝ),projectCoord S x,projectCoord S 0) = _
    rw [map_zero]
  simpa only [e,Atlas.force] using (u.finite_test h (0,x,0)).const_mul (-(-4/c))

#print axioms Atlas.flow_agrees
#print axioms Atlas.symplectic_limit
#print axioms Atlas.velocity_limit
#print axioms Atlas.force_limit
end ADM.Quantum.TorusAtlas
