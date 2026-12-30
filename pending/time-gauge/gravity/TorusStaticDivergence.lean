import TorusStaticFlux
import TorusStaticCut

/-! # Transversality follows from the vector constraint without an assumed polarization -/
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

theorem constant_flux {q B : Tensor R} (hq : Sym q) (hB : Sym B)
    (hc : ∀ i j k, chart.d k (q i j) = 0) (a : I) :
    flux q B a = -((∑ j, q a j * divT chart B j) + (∑ j, q a j * divT chart B j)) := by
  simp only [flux,hc,mul_zero,zero_sub,Derivation.leibniz,smul_eq_mul,
    zero_add,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, q a j * chart.d i (B i j)) = ∑ j, q a j * divT chart B j := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,divT]
  have h2 : (∑ i, ∑ j, q i a * chart.d j (B i j)) = ∑ i, q a i * divT chart B i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [hB i,hq i a]
    rw [← Finset.mul_sum]
    rfl
  rw [h1,h2]

theorem kill {z : Q} {v : Vec R} (hv : ∀ i, (∑ j, (g z).q i j * v j) = 0) :
    v = 0 := by
  funext a
  have h : (∑ i, (g z).b a i * ∑ j, (g z).q i j * v j) = 0 := by simp [hv]
  simp only [Finset.mul_sum,← mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_mul] at h
  change ∑ j, ADM.act (g z).b (g z).q a j * v j = 0 at h
  simpa [delta,(g z).inverse] using h

theorem transverse (hd : Ball s u.t (staticState r e)) (x p : Coord) :
    divT chart (response u r e x p) = 0 := by
  apply kill (z:=center u e r)
  intro i
  have h := flux_zero hd x p i
  rw [constant_flux (g _).sq (response_sym hd x p) (constant hd)] at h
  apply eval_ext
  intro y
  have he := congrArg (eval y) h
  rw [map_neg,map_add,map_zero] at he
  rw [map_zero]
  linarith

#print axioms constant_flux
#print axioms kill
#print axioms transverse

end ADM.Quantum.Osgood.Static
