import TorusStaticControl
import TorusStaticStationary

/-! # Two distinct scaling weights for a deformed flat torus -/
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

theorem inside (w : Window u a) (he : ‖e‖ ≤ a) (hr : |r-s| ≤ a) :
    Ball s u.t (staticState r e) := by
  apply w.inside
  rw [domain_iff]
  simp only [staticState,Prod.fst_zero,Prod.snd_zero,norm_zero]
  exact ⟨hr,⟨he,w.pos.le⟩,w.pos.le,w.pos.le⟩

theorem rescale_response (hr : Ball s u.t (staticState r e)) (hs : Ball s u.t (staticState s e))
    (x p : Coord) :
    response u r e x p = exp (s-r) • response u s e x (exp (s-r) • p) := by
  let b := exp (s-r)
  have h2 : exp (-(2*r)) = b * exp (-(2*s)) * b := by
    dsimp only [b]
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have h1 : exp (-r) = b * exp (-s) := by
    dsimp only [b]
    rw [← Real.exp_add]
    congr 1
    ring
  apply sub_eq_zero.mp
  apply unique hr
  · constructor
    · intro i j
      simp only [Pi.sub_apply,Pi.smul_apply,response_sym hr x p i j,
        response_sym hs x (exp (s-r) • p) i j]
    intro F hF ht hd
    rw [pair_sub,map_sub,pair_rate,map_smul,smul_eq_mul,
      cut_response hr x p F ⟨hF,ht,hd⟩,cut_response hs x (b • p) F ⟨hF,ht,hd⟩,
      map_smul,pair_rate,map_smul,smul_eq_mul,h2]
    dsimp only [b]
    ring
  · refine divergence_difference _ _ (transverse hr x p) ?_
    rw [LatticeLift.div_scale,transverse hs x (b • p),smul_zero]
  rw [pair_sub,pair_rate,trace hr x p,same hr hs,trace hs x (b • p),smul_smul,h1]
  rw [show -(2/c) * (b * exp (-s)) = exp (s-r) * (-(2/c) * exp (-s)) by dsimp [b]; ring,
    sub_self]

#print axioms inside
#print axioms rescale_response

end ADM.Quantum.Osgood.Static
