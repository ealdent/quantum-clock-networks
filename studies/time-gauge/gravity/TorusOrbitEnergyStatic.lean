import TorusOrbitEnergyMass

/-! # Static anisotropic background and the four real Hessian estimates -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
def staticState (r : ℝ) (e : Hom) : ChartState := (r,(e,0),0)

def staticHessian (u : Atlas s c) (e : Hom) (r : ℝ) (x p : Coord) : ℝ :=
  fderiv ℝ (fderiv ℝ u.H) (staticState r e) (0,x,p) (0,x,p)

def modalMass (x : Coord) := physicalMass (weakCoord x)

def modalSlope (x : Coord) := stiffness (weakCoord x)

def modalCurve (x : Coord) := ∑' i : Index, (K i ^ 2 * coefficient x.2 i)^2

structure StaticBounds (u : Atlas s c) (a : ℝ) (e : Hom) (L : ℝ) : Prop where
  one : 1 ≤ L
  gradient : ∀ r : ℝ, |r-s| ≤ a → ∀ x p : Coord,
    modalSlope x ≤ L * staticHessian u e r x p
  position : ∀ r : ℝ, |r-s| ≤ a → ∀ x : Coord,
    staticHessian u e r x 0 ≤ L * (modalMass x + modalCurve x)
  kinetic : ∀ r : ℝ, |r-s| ≤ a → ∀ p : Coord,
    modalMass p ≤ L * staticHessian u e r 0 p
  momentum : ∀ r : ℝ, |r-s| ≤ a → ∀ p : Coord,
    staticHessian u e r 0 p ≤ L * modalMass p

structure StaticScaling (u : Atlas s c) (a : ℝ) (e : Hom) : Prop where
  stationary : ∀ r : ℝ, |r-s| ≤ a → fderiv ℝ u.H (staticState r e) = 0
  scaling : ∃ V : Coord → ℝ, ∀ r : ℝ, |r-s| ≤ a → ∀ x p : Coord,
    staticHessian u e r x p = exp (s-r) * staticHessian u e s x (exp (s-r) • p) +
      (exp (r-s) - exp (s-r)) * V x

#print axioms StaticBounds
#print axioms StaticScaling
end ADM.Quantum.Osgood
