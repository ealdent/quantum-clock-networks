import TorusStaticSecant

/-! # The analytic quadratic kinetic coefficient without differentiating the unknown second momentum -/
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

def kinetic (z : Q) (B : Tensor R) := (g z).w * kin (g z).q B B

theorem kinetic_factor (z : Q) (B : Tensor R) (t : ℝ) :
    kinetic z (t • B) = (t^2) • kinetic z B := by
  rw [kinetic,kinetic,kin_scale_left,kin_scale_right,smul_smul,sq,mul_smul_comm]

theorem kinetic_jet {z : ℝ → Q} {P : ℝ → Tensor R} {A B : Tensor R}
    (hq : MatJet (fun t => (g (z t)).q) A) (hp : MatJet P B) :
    ∃ f, JetVariation (fun t => kinetic (z t) (P t)) f := by
  have h1 := pair_jet hp (hq.mul (hp.mul hq))
  have h2 := pair_jet hq hp
  have h3 := (TorusModuli.Hamilton.Force.inverse_jet hq).mul
    (h1.sub ((JetVariation.const (half R)).mul (h2.mul h2)))
  simp only [kinetic,kin,both_act,sym_transpose (g _).sq]
  exact ⟨_,h3⟩

theorem kinetic_average (hd : Ball s u.t (staticState r e)) (x p : Coord) :
    ContinuousAt (fun t => avg (kinetic (shape u r e x p t) (normalizedP u r e x p t))) 0 := by
  obtain ⟨_,h⟩ := second hd x p
  obtain ⟨_,ht⟩ := kinetic_jet (metric_jet hd x p) h
  exact ht.base.average.continuousAt

theorem kinetic_zero_jet (hd : Ball s u.t (staticState r e)) (x p : Coord) :
    JetVariation (fun t => kinetic (shape u r e x p t) (shiftedP u r e x p t)) 0 := by
  obtain ⟨_,h⟩ := second hd x p
  obtain ⟨_,ht⟩ := kinetic_jet (metric_jet hd x p) h
  have hv := JetVariation.line (0:R) 1
  have hz := (hv.mul hv).mul ht
  simp only [zero_smul,zero_add,mul_zero,zero_mul,add_zero] at hz
  refine hz.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [factor hd x p,kinetic_factor,smul_mul_assoc,one_mul,smul_smul,sq,smul_mul_assoc,one_mul]

#print axioms kinetic_factor
#print axioms kinetic_jet
#print axioms kinetic_average
#print axioms kinetic_zero_jet

end ADM.Quantum.Osgood.Static
