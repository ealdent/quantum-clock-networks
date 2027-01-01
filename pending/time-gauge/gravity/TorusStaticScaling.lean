import TorusStaticRescaling

/-! # An exact scaling law for the Hessian at every admissible static center -/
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

theorem law (hr : Ball s u.t (staticState r e)) (hs : Ball s u.t (staticState s e))
    (x p : Coord) :
    staticHessian u e r x p = exp (s-r) * staticHessian u e s x (exp (s-r) • p) +
      (exp (r-s) - exp (s-r)) * (-(2 * exp s) * TorusStaticCurv.coeff (center u e s) (frame x)) := by
  have he : exp r * exp (s-r) = exp s := by rw [← Real.exp_add]; congr 1; ring
  have he' : exp (r-s) * exp s = exp r := by rw [← Real.exp_add,sub_add_cancel]
  rw [hessian hr,hessian hs,rescale_response hr hs x p,kinetic_factor,map_smul,smul_eq_mul,
    same hr hs]
  generalize avg _ = A
  generalize TorusStaticCurv.coeff _ _ = B
  linear_combination 2 * exp (s-r) * A * he + 2 * B * he'

theorem rescaling (w : Window u a) (he : ‖e‖ ≤ a) : StaticScaling u a e := by
  have hs := inside w he (r:=s) (by simpa using w.pos.le)
  exact ⟨fun _ hr => stationary (inside w he hr),
    ⟨fun x => -(2 * exp s) * TorusStaticCurv.coeff (center u e s) (frame x),
      fun _ hr => law (inside w he hr) hs⟩⟩

#print axioms law
#print axioms rescaling

end ADM.Quantum.Osgood.Static
