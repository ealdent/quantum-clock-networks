import TorusCanonicalTidalSum

/-! Separate the time-local metric calibration from the free packet rotation. -/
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
open Fock (waveLabel)
open ADM.Slice.WaveSharp (phase_add)

/-- The free Hermitian pair field, with the fixed chart rephasing. -/
def packetField (p : Profile δ) (u : Slot) (η : ℝ) (y : Point) (i : Site)
    (x : Space) : Space :=
  signedField i (fun b => Fock.Convention.packet (packet p u η y) (waveLabel (i,b))) x

theorem rotate_signed (θ : Site → ℝ) (i : Site) (L : Bool → ℂ) (hx : regular x) :
    signedField i L (rotate θ x) =
      rotate θ (signedField i (fun b => conj (rotor (θ i)) * L b) x) := by
  simp only [signedField,rotate_raise θ _ hx,rotate_lower θ _ hx,
    map_sum,map_add,map_smul,map_mul,starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show slotAngle θ (.inr (i,b)) = θ i from rfl]
  module

theorem rotate_packet (p : Profile δ) (u : Slot) (η Δ : ℝ) (y : Point)
    {θ : Site → ℝ} (hθ : θ i = siteFreq i * Δ) (hx : regular x) :
    packetField p u η y i (rotate θ x) =
      rotate θ (packetField p u (η+Δ) y i x) := by
  rw [packetField,packetField,rotate_signed _ _ _ hx]
  apply congrArg (rotate θ)
  congr 1
  funext b
  rw [Fock.Convention.packet_label,Fock.Convention.packet_label,packet,packet,
    rotor_conj,rotor_phase,neg_neg,hθ,Fock.label_frequency,
    show LatticeTT.freq (i,b).1.1.val = siteFreq i from rfl,
    show siteFreq i * (η+Δ) - ADM.Slice.WaveSharp.angle (waveLabel (i,b)).1 y =
      siteFreq i * Δ + (siteFreq i * η - ADM.Slice.WaveSharp.angle (waveLabel (i,b)).1 y)
      by ring,phase_add]
  ring

theorem packet_transfer (p : Profile δ) (hb : Matched s β) (hc : c ≠ 0) (t : ℝ)
    (hi : i ∈ A) (y : Point) (u : Slot) (hx : regular x) :
    let U := model s c t A
    let τ := proper s c t
    localField p β c τ i y u (U x) =
      U (Complex.ofReal (Real.sqrt β.hbar / (2 * exp (3*(s+t)))) •
        packetField p u (DeSitter.eta c τ) y i x) := by
  dsimp only
  rw [local_transfer p hb hc t hi y u hx,packetField,← signedField_scale]
  apply congrArg (model s c t A)
  congr 1
  funext b
  exact tetrad_packet p hc β.hbar_pos.le u s t y i b

#print axioms rotate_packet
#print axioms packet_transfer
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
