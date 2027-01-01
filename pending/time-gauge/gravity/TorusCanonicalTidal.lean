import TorusCanonicalTidalEvolution

/-! # Tidal response of the calibrated finite-site propagator -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}
open AntiWick.Infinite (Space neutral)
open TorusSpace (Point)
open LatticeTT (freq pol turn)
open ADM.Slice.WaveSharp (angle)
variable {A : Finset Site} {x : Space} {δ : ℝ}

open Smear (Profile)

theorem between_comp (s c : ℝ) (A : Finset Site) (r t q : ℝ) (x : Space) :
    between s c A t q (between s c A r t x) = between s c A r q x := by
  simp only [between,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    propagate_comp]

theorem between_packet (p : Profile δ) (s r t η : ℝ) (hc : c ≠ 0)
    (hi : i ∈ A) (y : Point) (u : Slot) (hx : regular x) :
    packetField p u η y i (between s c A r t x) =
      between s c A r t (packetField p u (η + (elapsed s c t - elapsed s c r)) y i x) := by
  obtain ⟨v,hv,rfl⟩ : ∃ v, regular v ∧ between s c A 0 r v = x :=
    ⟨(between s c A 0 r).symm x,((between_good s c A 0 r).inv.domain x).mpr hx,
      (between s c A 0 r).apply_symm_apply _⟩
  rw [between_comp,between_launch p s t η hc hi y u hv,
    between_launch p s r _ hc hi y u hv,between_comp,add_assoc η,sub_add_cancel]

theorem between_geometric (p : Profile δ) (s r t : ℝ) (hc : c ≠ 0)
    (hi : i ∈ A) (y : Point) (u : Slot) (hx : regular x) :
    packetField p u (DeSitter.eta c (proper s c r)) y i (between s c A r t x) =
      between s c A r t (packetField p u (DeSitter.eta c (proper s c t)) y i x) := by
  rw [between_packet p s r t _ hc hi y u hx,elapsed_eq s t hc,elapsed_eq s r hc,
    show ∀ a b d : ℝ, a + (b - d - (a - d)) = b from fun _ _ _ => by ring]

/-- Full number-domain identity at arbitrary endpoints for the actual
quadratic propagator. The input is calibrated at r, and the right-hand
packet carries the relative conformal time, with no initial phase. -/
theorem evolve (p : Profile δ) (hb : Matched s β) (hc : c ≠ 0) (r t : ℝ)
    (A : Finset Site) (y : Point) (u : Slot) (hx : regular x) :
    let U := (meter s c A r).trans (propagate s c A r t)
    (∑ i ∈ A, localField p β c (proper s c t) i y u (U x)) =
      U (Complex.ofReal (Real.sqrt β.hbar / (2 * exp (3*(s+t)))) •
        ∑ i ∈ A, packetField p u (elapsed s c t - elapsed s c r) y i x) := by
  have hm := ((between_good s c A r t).domain x).mpr hx
  have eq := finite_calibration p hb hc t A y u hm
  have hb' : (∑ i ∈ A, packetField p u 0 y i (between s c A r t x)) =
      between s c A r t (∑ i ∈ A, packetField p u (elapsed s c t - elapsed s c r) y i x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [between_packet p s r t 0 hc hi y u hx,zero_add]
  rw [hb',← map_smul] at eq
  simpa only [between,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
    using eq

#print axioms between_packet
#print axioms between_geometric
#print axioms evolve
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
