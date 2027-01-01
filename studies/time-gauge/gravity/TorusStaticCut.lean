import TorusStaticResponse

/-! # The prescribed transverse traceless projection of the exact response -/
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

theorem cut_response (F : Tensor R) (hF : Free F) :
    avg (pair F (response u r e x p)) = exp (-(2*r)) * avg (pair F (frame p)) := by
  have hv := (pair_jet (MatJet.const F) (response_jet hd x p)).base.average
  simp only [zero_pair,zero_add] at hv
  have he : (fun t => avg (pair F (shiftedP u r e x p t))) =ᶠ[𝓝 (0:ℝ)]
      fun t => t * (exp (-(2*r)) * avg (pair F (frame p))) := by
    filter_upwards [TorusAtlas.line_inside u hd x p] with t ht
    rw [shiftedP,path,u.decoded_momentum ht,pair_add,map_add,
      (u.complement _).cut F hF.sym hF.trace hF.div,add_zero,TorusAtlas.line_scale]
    simp only [line,staticState,Prod.snd_add,Prod.smul_snd,zero_add,map_smul frame,
      pair_rate,map_smul,smul_eq_mul]
    ring
  apply hv.unique
  simpa only [one_mul] using
    (((hasDerivAt_id' (0:ℝ)).mul_const (exp (-(2*r))*avg (pair F (frame p)))).congr_of_eventuallyEq he)

theorem correction : Complement (response u r e x p - exp (-(2*r)) • frame p) := by
  constructor
  · intro i j
    simp only [Pi.sub_apply,Pi.smul_apply,response_sym hd x p i j,(frame_free p).sym i j]
  intro F hs ht hdv
  rw [pair_sub,map_sub,pair_rate,map_smul,smul_eq_mul,
    cut_response hd x p F ⟨hs,ht,hdv⟩,sub_self]

#print axioms cut_response
#print axioms correction

end ADM.Quantum.Osgood.Static
