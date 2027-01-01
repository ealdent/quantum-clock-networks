import SliceSpeedReading

/-! # A uniformly moving Einstein detector with an order-h commutator at every time -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology
open Quantum
open Quantum.TorusAtlas (Atlas Gauge shearUnit)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusAtlas.Homogeneous (reading signal initialSpeed field field_smooth)
open Quantum.Motion (Launch WaveBounds label)
open Quantum.Motion.Readout (detector meter pointer speed speed_pos)
open Quantum.Sharp.Free (path U_eq_packet)
open Quantum.AntiWick.Infinite (neutral physical_norm embed)
open Quantum.AntiWick.Infinite.Packet (Labels Localized)
open Quantum.AntiWick.Infinite.Packet.Chart (quantum_hbar)
open Quantum.Osgood (Detector Barrier Track Probe BddTwo UniformZero classicalRate
  classicalRate_bound fullBracket fullBracket_joint physical_bracket unitFrame packetState
  packetState_norm atPlanck atPlanck_pos atPlanck_width atPlanck_limit clockK clockU bracket
  shearProbe_smooth shearDetector_lifts shearX)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {s c a T ε δ p r t h : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- A strict speed margin L yields the quantitative lower bound at every
time, with one threshold on h for the whole clock segment. -/
theorem speed_floor (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {L : ℝ} (hL : 0 ≤ L) (hs : L < speed u a j p) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      let A := path β ρ w h
      let Y := meter a ρ j h
      L ≤ ‖velocity A h Y t‖ ∧
        L^2 / (2 * pathPrice w) * h ≤
          ‖view A h Y t * velocity A h Y t - velocity A h Y t * view A h Y t‖ := by
  have hp := q.segment.localized β ρ
  filter_upwards [self_mem_nhdsWithin,meter_expect_floor q w hb hp hs] with h hh he t ht
  exact view_expect_floor (path β ρ w h) hh (Motion.Readout.hermitian a ρ j h)
    (hp.unit h hh) (pathPrice_pos w) (path_bound β ρ w h t) hL (he t ht)

/-- Explicit constants matching the earlier subinterval witness. -/
theorem speed_exact (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      let A := path β ρ w h
      let Y := meter a ρ j h
      speed u a j p / 2 ≤ ‖velocity A h Y t‖ ∧
        (speed u a j p / 2)^2 / (2 * pathPrice w) * h ≤
          ‖view A h Y t * velocity A h Y t - velocity A h Y t * view A h Y t‖ :=
  speed_floor q w hb β ρ (half_pos (speed_pos w.pos q.clock)).le
    (half_lt_self (speed_pos w.pos q.clock))

/-- Positive constants are common to all wave frames and shear widths.
The small-h threshold is allowed to depend on the chosen quantization. -/
theorem speed_commutator (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a) :
    ∃ κ > 0, ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width),
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
        let A := path β ρ w h
        let Y := meter a ρ j h
        κ * h ≤ ‖view A h Y t * velocity A h Y t - velocity A h Y t * view A h Y t‖ := by
  have hs := half_pos (speed_pos w.pos q.clock)
  refine ⟨_,div_pos (pow_pos hs 2) (mul_pos (by norm_num : (0:ℝ) < 2) (pathPrice_pos w)),?_⟩
  intro β ρ
  exact (speed_exact q w hb β ρ).mono fun _ he t ht => (he t ht).2

/-- A single bounded detector is strictly moving throughout the observation
window and its velocity stays bounded even as h tends to zero. -/
theorem speed_uniform (q : Launch u a j p T ε γ) (w : Window u a) (hb : WaveBounds u a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    ∃ L > 0, ∃ M > 0, ∃ κ > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ T →
      let A := path β ρ w h
      let Y := meter a ρ j h
      L ≤ ‖velocity A h Y t‖ ∧ ‖velocity A h Y t‖ ≤ M ∧
        κ * h ≤ ‖view A h Y t * velocity A h Y t - velocity A h Y t * view A h Y t‖ := by
  obtain ⟨M,hM,hcap⟩ := meter_velocity_bound β ρ w j
  have hs := half_pos (speed_pos w.pos q.clock)
  refine ⟨_,hs,_,hM,_,div_pos (pow_pos hs 2) (mul_pos (by norm_num : (0:ℝ) < 2)
    (pathPrice_pos w)),?_⟩
  filter_upwards [self_mem_nhdsWithin,speed_exact q w hb β ρ] with h hh he t ht
  exact ⟨(he t ht).1,hcap h hh t,(he t ht).2⟩

#print axioms speed_floor
#print axioms speed_exact
#print axioms speed_commutator
#print axioms speed_uniform

end ADM.Slice
