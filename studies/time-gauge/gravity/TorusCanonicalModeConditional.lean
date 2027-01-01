import TorusCanonicalModeTracks

/-! # Finite occupation and shrinking display bins in the same limit -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open scoped Real Topology InnerProductSpace ComplexConjugate
open ADM.Slice (X)
open ADM.Slice.WaveSharp (Momentum angle phase phase_norm phase_neg phase_add)
open ADM.Slice.Tidal
open Smear (Profile)
open Scalar (omega)
open Fock (ground embed)
open Fock.Pulse (U U_norm U_zero U_deriv localUnitary localUnitary_shift)
open Apparatus (mean mean_eq)
open Measurement (epoch)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1300000
variable {δ δ' s c a radius ν : ℝ} {p : Profile δ} {b : Slot}

variable {q : Profile δ'} {d : Slot}
variable (F : Line q d ν)

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {J : Reserve E} {D : Layout J} {u₀ : Atlas s c}
  {w : Window u₀ a} {ρ : TorusQuantum.Width} {P : Apparatus ρ w D}
  {β : ScaleTT.Frame} {L : ArrayClock p b s c a}
  {G : Geometry L.scan q radius} (R : Protocol P L (family G.line))


open AntiWick.Infinite (AllMode AllOcc neutral End)
open TorusAtlas.Clip.Boundary (particles particles_dense)
open Pair.Sample (ev IsPOVM)
open scoped Classical
variable {B : Device} {u : ℂ × ℂ} {t : ℝ}

def cell (t h : ℝ) := Icc (t-R.radiusAt h) (t+R.radiusAt h)

def weight (β : ScaleTT.Frame) (u : ℂ × ℂ) (B : Device) (t h : ℝ) :=
  Quotient.selected β ρ w (prepare R u) (R.effects B) (Pair.History.uniform a) h
    (Quotient.outputs R.display (cell R t h) h)

def probability (β : ScaleTT.Frame) (u : ℂ × ℂ) (B : Device) (t h : ℝ) :=
  Quotient.flag_given β ρ w (prepare R u) (R.effects B) R.display R.keep
    (Pair.History.uniform a) (cell R t h) h

theorem finite_readout (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B) (ht : |t| < a) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, 0 < weight R β u B t h) ∧
      Tendsto (probability R β u B t) (𝓝[>] (0:ℝ)) (𝓝 (prediction s c (state G.line u) B t)) :=
  Quotient.flag_simultaneous β ρ w (fun h _ => R.valid hs hb h)
    (fun h _ => normalized R hu h) (tracks R hm hu hs hb hi)
    (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 24) (tail R hm hu hs hb)
    R.count_limit R.radius_rate.1 R.radius_rate.2 ht

def pairRead (β : ScaleTT.Frame) (u : ℂ × ℂ) (t : ℝ) (y : X) (h : ℝ) : ℂ :=
  fromPair
    (probability R β u (realMeter q G.component y G.strength) t h)
    (probability R β u (meter q G.component y G.strength) t h)

def active (β : ScaleTT.Frame) (u : ℂ × ℂ) (t : ℝ) (y : X) (h : ℝ) :=
  0 < weight R β u (realMeter q G.component y G.strength) t h ∧
  0 < weight R β u (meter q G.component y G.strength) t h

theorem pairRead_converges (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (ht : |t| < a) {y : X} (hy : SilentShift L.scan y) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, active R β u t y h) ∧
    Tendsto (pairRead R β u t y) (𝓝[>] (0:ℝ)) (𝓝 (G.target s c t u y)) := by
  obtain ⟨hp,hr⟩ := finite_readout R hm hu (real_self q G.component y G.strength)
    (real_norm ..) (real_blind hy q G.component G.strength) ht
  obtain ⟨hq,hi⟩ := finite_readout R hm hu (meter_self q G.component y G.strength)
    (meter_norm ..) (independent hy q G.component G.strength) ht
  exact ⟨hp.and hq,(fromPair_cont.tendsto (_, _)).comp (hr.prodMk_nhds hi)⟩

#print axioms finite_readout
#print axioms pairRead_converges

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
