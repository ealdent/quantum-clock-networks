import TorusStaticKinetic
import LatticeChartLinearScalar
import TorusStaticCurv

/-! # Desingularizing the actual Hamiltonian on the anisotropic background -/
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

theorem rescaled {d : TorusAtlas.State} (hd : Ball s u.t d) :
    u.H d = Real.exp d.1 * reducedEnergy (u.core d) (u.P d) := by
  have he := u.energy hd
  rw [Atlas.W,initial_energy,sub_right_comm] at he
  have e := congrArg avg (sub_eq_zero.mp he)
  rw [map_sub,map_smul,smul_eq_mul,pair_comm (g (u.z d)).q (u.P d)] at e
  rw [sq] at e
  have eq : reducedEnergy (u.z d) (u.P d) = (c/2) * avg (pair (u.P d) (g (u.z d)).q) := by
    rw [reducedEnergy,EinsteinVertex.action,kin,pair_comm (g (u.z d)).q (u.P d)]
    exact e
  rw [Atlas.z,reducedEnergy_scale _ _ _ (u.sym d)] at eq
  rw [u.scale_law,eq,Atlas.scaleMomentum,HJ.Flow.hubble]
  change -( -c/4) * (2 * avg (pair (u.P d) (u.q d))) = c/2 * avg (pair (u.P d) (u.q d))
  ring



def quotient (u : Atlas s c) (r : ℝ) (e : Hom) (x p : Coord) (t : ℝ) : ℝ :=
  exp r * (avg (kinetic (shape u r e x p t) (normalizedP u r e x p t)) -
    TorusStaticCurv.coeff (shape u r e x p t) (frame x))

variable (hd : Ball s u.t (staticState r e)) (x p : Coord)
include hd

theorem taylor :
    ContinuousAt (quotient u r e x p) 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), u.H (path r e x p t) = t^2 * quotient u r e x p t := by
  obtain ⟨hc,hq⟩ := TorusStaticCurv.shape_expansion hd x p
  refine ⟨continuousAt_const.mul ((kinetic_average hd x p).sub hc), ?_⟩
  filter_upwards [TorusAtlas.line_inside u hd x p, hq] with t ht h
  rw [rescaled ht]
  have he : (path r e x p t).1 = r := by simp [path,line,staticState]
  rw [he]
  change exp r * (avg (kinetic (shape u r e x p t) (shiftedP u r e x p t)) -
    EinsteinVertex.action (shape u r e x p t)) = _
  rw [factor hd x p,kinetic_factor,map_smul,smul_eq_mul,h,quotient]
  ring

#print axioms rescaled
#print axioms taylor

end ADM.Quantum.Osgood.Static
