import TorusWaveReadUniform
import TorusWaveReadCubic

/-! # Finite-shot recovery of the internal scale with the same two wave settings -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.WaveRead
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open InsideWave Short AntiWick.Infinite.Packet
variable {s c a d : ℝ} {u : Atlas s c} {i j k : Site} {b : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open TorusRead (balanced balanced_unit probability probability_stable)
variable {α β : Labels} {p q : ℝ → ↥neutral} {R : Finset AllMode} {C : ℝ}
  {A : Family} {L K κ ν ε : ℝ}

open Boundary (law law_probability observed sampling)
open MeasureTheory

theorem timing (arms : Arms α β R C p q) (hc : Dial A κ s ν p q) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v ∈ Icc 0 (halfPeriod ν), ∀ η > 0, ∀ N : ℕ, 0 < N →
      (law (channels A κ s p q h v) N).real
        {w | h*((η+ε)/sensitivity ν) < |observedScale s h ν w - (s+h*v)|} ≤
        2 / (4 * (N:ℝ) * η^2) := by
  filter_upwards [self_mem_nhdsWithin,hc.law _ (duration_pos hc.nonzero).le _ he]
    with h hh he' v hv η hη N hN
  change 0 < h at hh
  have hp := arms.channels_mem A κ s hh v
  letI := law_probability hp N
  have hs := sampling hp hN hη
  rw [Fintype.card_bool,Nat.cast_ofNat] at hs
  refine (measureReal_mono ?_).trans hs
  intro w hw
  change η < ‖observed w - channels A κ s p q h v‖
  by_contra! hn
  have hd := (estimate_error hc.nonzero hv (observed w)).trans (div_le_div_of_nonneg_right
    ((norm_sub_le_norm_sub_add_norm_sub _ (channels A κ s p q h v) _).trans
    (add_le_add hn (he' _ hv))) (sensitivity_pos hc.nonzero).le)
  change h*((η+ε)/sensitivity ν) < |observedScale s h ν w - (s+h*v)| at hw
  rw [observedScale,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hh] at hw
  exact (not_le.mpr hw) (mul_le_mul_of_nonneg_left hd hh.le)


#print axioms timing

end ADM.Quantum.TorusAtlas.Clip.WaveRead
