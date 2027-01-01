import TorusStaticKinetic
import TorusStaticRic

/-! # The scalar constraint fixes the trace of the linearized momentum -/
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

variable (hd : Ball s u.t (staticState r e)) (x p : Coord)
include hd

theorem trace :
    pair (g (center u e r)).q (response u r e x p) =
      (-(2/c)*exp (-r)) • TorusStaticRic.variation (center u e r) (frame x) := by
  have hv := TorusStaticRic.variation_jet (z := shape u r e x p) (frame_free x).sym
    (by rw [shape_zero]; exact constant hd) (by rw [shape_zero]; exact affine hd x p)
  have hr := pair_jet (metric_jet hd x p) (response_jet hd x p)
  rw [initial hd x p,pair_zero,zero_add,shape_zero] at hr
  rw [shape_zero] at hv
  have hj := hr.sub (((kinetic_zero_jet hd x p).sub hv).smul (2/c*exp (-r)))
  rw [zero_sub,smul_neg,← neg_smul,← neg_mul] at hj
  have he : ∀ᶠ t in 𝓝 (0:ℝ), scalarEq (shape u r e x p t) (2/c*exp (-r)) (shiftedP u r e x p t) = 0 := by
    filter_upwards [TorusAtlas.line_inside u hd x p] with t ht
    simpa only [TorusAtlas.line_scale] using u.scalar ht
  apply sub_eq_zero.mp
  apply eval_ext
  intro y
  exact (hj.base.pointwise y).unique
    ((JetVariation.const 0).base.pointwise y |>.congr_of_eventuallyEq
      (he.mono fun _ ht => congrArg (eval y) ht))

theorem trace_mean :
    avg (pair (g (center u e r)).q (response u r e x p)) = 0 := by
  rw [trace hd x p,map_smul,TorusStaticRic.avg_variation _ _ (constant hd),smul_zero]

theorem trace_p : pair (g (center u e r)).q (response u r e 0 p) = 0 := by
  rw [trace hd 0 p,map_zero,TorusStaticRic.variation_zero,smul_zero]

#print axioms trace
#print axioms trace_mean
#print axioms trace_p

end ADM.Quantum.Osgood.Static
