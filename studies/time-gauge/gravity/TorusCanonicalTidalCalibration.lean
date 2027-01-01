import TorusCanonicalTidalDetector

/-! # Instantaneous metric calibration of the finite, charged tidal fields -/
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

/-- Instantaneous tidal readout obtained from the same change of variables
as `install`. There is no dependence on a free launch phase on the right. -/
theorem site_calibration (p : Profile δ) (hb : Matched s β) (hc : c ≠ 0) (t : ℝ)
    (hi : i ∈ A) (y : Point) (u : Slot) (hx : regular x) :
    let U := meter s c A t
    localField p β c (proper s c t) i y u (U x) =
      U (Complex.ofReal (Real.sqrt β.hbar / (2 * exp (3*(s+t)))) •
        packetField p u 0 y i x) := by
  let θ := angleAt s c t
  obtain ⟨v,hv,rfl⟩ : ∃ v, regular v ∧ rotate θ v = x :=
    ⟨(rotate θ).symm x,((rotate_admissible θ).inv.domain x).mpr hx,
      (rotate θ).apply_symm_apply _⟩
  have he := rotate_packet (i := i) p u 0 (DeSitter.eta c (proper s c t)) y
    (θ := θ) rfl hv
  dsimp only
  rw [he,zero_add,← map_smul]
  exact packet_transfer p hb hc t hi y u hv

theorem finite_calibration (p : Profile δ) (hb : Matched s β) (hc : c ≠ 0) (t : ℝ)
    (A : Finset Site) (y : Point) (u : Slot) (hx : regular x) :
    let U := meter s c A t
    (∑ i ∈ A, localField p β c (proper s c t) i y u (U x)) =
      U (Complex.ofReal (Real.sqrt β.hbar / (2 * exp (3*(s+t)))) •
        ∑ i ∈ A, packetField p u 0 y i x) := by
  dsimp only
  rw [Finset.smul_sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => site_calibration p hb hc t hi y u hx

theorem finite_calibration_one (p : Profile δ) (hb : Matched 0 β) (hc : c ≠ 0) (t : ℝ)
    (A : Finset Site) (y : Point) (u : Slot) (hx : regular x) :
    let U := meter 0 c A t
    (∑ i ∈ A, localField p β c (t/hubble c) i y u (U x)) =
      U (Complex.ofReal (Real.sqrt β.hbar / (2 * exp (3*t))) •
        ∑ i ∈ A, packetField p u 0 y i x) := by
  simpa only [proper,zero_add] using finite_calibration p hb hc t A y u hx

#print axioms site_calibration
#print axioms finite_calibration
#print axioms finite_calibration_one
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
