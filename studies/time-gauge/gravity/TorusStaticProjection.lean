import TorusStaticQuadratic

/-! # The prescribed transverse momentum controls both sides of the physical norm -/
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

theorem split (B A : Tensor R) (hc : Complement (B-A)) (hf : Free A) :
    avg (pair B B) = avg (pair (B-A) (B-A)) + avg (pair A A) := by
  have h := hc.cut A hf.sym hf.trace hf.div
  rw [pair_sub,map_sub] at h
  rw [sub_pair,pair_sub,pair_sub,map_sub,map_sub,map_sub,pair_comm B A]
  linarith only [h]

theorem frame_norm (p : Coord) (t : ℝ) :
    avg (pair (t • frame p) (t • frame p)) = t^2 * modalMass p := by
  rw [modalMass,mass_frame,rate_pair,pair_rate,smul_smul,map_smul,smul_eq_mul,sq]

theorem mass_pos (p : Coord) : 0 ≤ modalMass p := by
  rw [modalMass,mass_frame]
  exact LatticeGauge.normSq _

theorem slope_pos (x : Coord) : 0 ≤ modalSlope x := by
  rw [modalSlope_frame]
  exact Finset.sum_nonneg fun _ _ => LatticeGauge.normSq _

theorem curve_pos (x : Coord) : 0 ≤ modalCurve x :=
  (slope_pos x).trans (modalSlope_le_modalCurve x)

variable (hd : Ball s u.t (staticState r e))
include hd

theorem projected (x p : Coord) :
    exp (-(2*r))^2 * modalMass p ≤ avg (pair (response u r e x p) (response u r e x p)) := by
  rw [split _ _ (correction hd x p) ((frame_free p).scale _),frame_norm]
  exact le_add_of_nonneg_left (LatticeGauge.normSq _)

theorem projected_upper (p : Coord) :
    avg (pair (response u r e 0 p) (response u r e 0 p)) ≤
      1297 * (exp (-(2*r))^2 * modalMass p) := by
  let B := response u r e 0 p
  let A := exp (-(2*r)) • frame p
  have hf : Free A := (frame_free p).scale _
  have hc : Complement (B-A) := correction hd 0 p
  have h := control hd (B-A) hc (divergence_difference B A (transverse hd 0 p) hf.div)
  have hneg (v : R) : (-v)^2=v^2 := by
    apply eval_ext
    intro y
    rw [map_pow,map_neg,neg_sq,map_pow]
  rw [pair_sub (g (center u e r)).q,show pair (g (center u e r)).q B = 0 from trace_p hd p,zero_sub,hneg] at h
  have hh := trace_sq u r e A
  rw [split B A hc hf,← frame_norm]
  change _ ≤ 1297 * avg (pair A A)
  linarith only [h,hh]

#print axioms split
#print axioms frame_norm
#print axioms mass_pos
#print axioms slope_pos
#print axioms curve_pos
#print axioms projected
#print axioms projected_upper

end ADM.Quantum.Osgood.Static
