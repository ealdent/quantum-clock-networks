import TorusHamiltonIdentity

/-! # First variation of the full generator with a variable shifted momentum -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Hamilton
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open EinsteinKinetic (MatJet)
open LatticeShear (generator)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000


open EinsteinKinetic (VecJet lie_jet)

theorem motion_jet {z : ℝ → Q} {π : ℝ → Tensor R} {q W : Tensor R} {w : R}
    (N : R) (X : Vec R) (hq : MatJet (fun t => (g (z t)).q) q)
    (hw : JetVariation (fun t => (g (z t)).w) w) (hp : MatJet π W) :
    ∃ D, MatJet (fun t => motion (z t) N X (π t)) D := by
  have hb := hq.mul (hp.mul hq)
  have ht := (JetVariation.const (half R)).mul (pair_jet hq hp)
  have hn := ((hb.sub (hq.scale ht)).scale ((JetVariation.const 2).mul hw)).left N
  have hx : VecJet (fun _ => X) 0 := fun _ => JetVariation.const _
  have h := hn.add (lie_jet hx hq)
  simp only [motion,both_act,sym_transpose (g _).sq]
  exact ⟨_,h⟩

theorem central {P D V : ℝ → Tensor R} {p v : Tensor R}
    (hp : MatJet P p) (hv : MatJet V v) (h : D = fun t => P t - P 0) :
    HasDerivAt (fun t => avg (pair (D t) (V t))) (avg (pair p (V 0))) 0 := by
  subst D
  simpa only [sub_zero,sub_self,zero_pair,add_zero] using
    (pair_jet (hp.sub (MatJet.const (P 0))) hv).base.average

#print axioms motion_jet
#print axioms central

end ADM.Quantum.TorusModuli.Hamilton
