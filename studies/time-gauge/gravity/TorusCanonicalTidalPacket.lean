import TorusCanonicalTidalCreation
import TorusCanonicalRotationFree

/-! The absolute and relative phases of the actual orthonormal-frame packet. -/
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
open TorusSpace (Point)
open Smear (Profile)
open Fock (WaveMode waveLabel)
open ADM.Slice.WaveSharp (phase phase_add)
variable {δ : ℝ}

/-- A relative change of the log clock rotates signed *creation*
coefficients by the conjugate of the ket rotation. -/
theorem packet_turn (p : Profile δ) (u : Slot) (x : Point) (s r t : ℝ)
    (hc : c ≠ 0) (j : WaveMode) :
    packet p u (DeSitter.eta c (proper s c t)) x (waveLabel j) =
      conj (rotor (wave s c t j.1 - wave s c r j.1)) *
        packet p u (DeSitter.eta c (proper s c r)) x (waveLabel j) := by
  rw [packet,packet,rotor_conj,rotor_phase,neg_neg,← mul_assoc,← phase_add]
  rw [Fock.label_frequency,← show siteFreq j.1 = LatticeTT.freq j.1.1.val from rfl,
    angle_eq _ _ hc,angle_eq _ _ hc]
  congr 2
  ring

/-- `Convention.packet` is independent of time and the calibration. -/
theorem chart_turn (p : Profile δ) (u : Slot) (x : Point) (s r t : ℝ)
    (hc : c ≠ 0) (j : WaveMode) :
    Fock.Convention.packet (packet p u (DeSitter.eta c (proper s c t)) x) (waveLabel j) =
      conj (rotor (wave s c t j.1 - wave s c r j.1)) *
        Fock.Convention.packet (packet p u (DeSitter.eta c (proper s c r)) x) (waveLabel j) := by
  rw [Fock.Convention.packet_label,Fock.Convention.packet_label,
    packet_turn p u x s r t hc j]
  ring

/-- The actual tetrad coefficient obtained from the sine-first standing
modes, including smearing and the orthonormal-frame factor. -/
def tetrad (p : Profile δ) (c h : ℝ) (u : Slot) (τ : ℝ) (x : Point)
    (i : Site) (b : Bool) : ℂ :=
  Complex.ofReal ((size c τ ^ 2)⁻¹) * ((area p (waveLabel (i,b)).1 : ℂ) *
    chartCreation h (Mode.read c (TensorForm.forward_ne i.1.property) i.2 u τ x) b)

theorem tetrad_packet (p : Profile δ) (hc : c ≠ 0) (hh : 0 ≤ h) (u : Slot)
    (s t : ℝ) (x : Point) (i : Site) (b : Bool) :
    tetrad p c h u (proper s c t) x i b =
      Complex.ofReal (Real.sqrt h / (2 * exp (3 * (s+t)))) *
        Fock.Convention.packet (packet p u (DeSitter.eta c (proper s c t)) x)
          (waveLabel (i,b)) := by
  have hs := Mode.packet_local p c hh (Fock.label_ne (i,b)) i.2 u (proper s c t) x
  have he : size c (proper s c t) ^ 3 = exp (3 * (s+t)) := by
    rw [size_eq _ _ hc,show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num,Real.exp_nat_mul]
  rw [he,show ((waveLabel (i,b)).1,i.2) = waveLabel (i,b) from rfl] at hs
  rw [tetrad,signed,Fock.Convention.packet_label]
  convert congrArg (fun v => Fock.Convention.factor b * v) hs using 1 <;> dsimp only <;> ring


theorem tetrad_transfer (p : Profile δ) (hc : c ≠ 0) (hh : 0 ≤ h) (u : Slot)
    (s r t : ℝ) (x : Point) (i : Site) (b : Bool) :
    tetrad p c h u (proper s c t) x i b =
      (exp (-3 * (t-r)) : ℂ) * conj (rotor (wave s c t i - wave s c r i)) *
        tetrad p c h u (proper s c r) x i b := by
  rw [tetrad_packet p hc hh,tetrad_packet p hc hh,chart_turn p u x s r t hc (i,b)]
  have hs : Real.sqrt h / (2 * exp (3 * (s+t))) =
      exp (-3 * (t-r)) * (Real.sqrt h / (2 * exp (3 * (s+r)))) := by
    rw [show 3 * (s+t) = 3*(s+r) + 3*(t-r) by ring,Real.exp_add,neg_mul,Real.exp_neg]
    field_simp
  rw [hs,Complex.ofReal_mul]
  dsimp only
  ring

theorem tetrad_one (p : Profile δ) (hc : c ≠ 0) (hh : 0 ≤ h) (u : Slot)
    (t : ℝ) (x : Point) (i : Site) (b : Bool) :
    tetrad p c h u (t / hubble c) x i b =
      Complex.ofReal (Real.sqrt h / (2 * exp (3*t))) *
        (conj (rotor (wave 0 c t i)) *
          Fock.Convention.packet (packet p u (-1/hubble c) x) (waveLabel (i,b))) := by
  have e := tetrad_packet p hc hh u 0 t x i b
  rw [chart_turn p u x 0 0 t hc (i,b),eta_eq 0 0 hc] at e
  simpa only [wave_eq 0 c 0,elapsed,Real.exp_zero,neg_zero,sub_self,mul_zero,sub_zero,
    proper,zero_add,mul_one] using e

#print axioms packet_turn
#print axioms tetrad_packet
#print axioms tetrad_transfer
#print axioms tetrad_one
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
