import TorusCanonicalProtocolHistory

/-! # Signal dynamics conditioned only on the displayed clock reading -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

open ADM.Slice (X)
open ADM.Slice.WaveSharp (phase phase_norm phase_add angle)
open Smear (Profile)
open Scalar (omega)
open HJ.Flow (hubble)
open Measurement (epoch epoch_gap)
open scoped Real
namespace Spectrum
variable {δ r t d : ℝ} {b : Slot} {p : Profile δ} {m : Fock.Mode}

open Pair.Sample (ev IsPOVM)
open Trials (Record empirical risk weight)
open scoped BigOperators Classical
variable {A : Finset Site} {ρ w J} {D : Layout J} (P : Apparatus ρ w D)
variable {N count : ℝ → ℕ} {n : ℕ} {radius : ℝ}

open Fock.Pulse (U U_norm U_zero localUnitary)
open Apparatus (mean)
variable (L : ArrayClock p b s c a) {x : Fock.Space} {B : Device}

variable {P L} (R : Protocol P L K)

open MeasureTheory
variable {β : ScaleTT.Frame}

def Protocol.conditional (β : ScaleTT.Frame) (x : Fock.Space) (B : Device)
    (μ : Measure ℝ) (bin : Set ℝ) :=
  Quotient.flag_given β ρ w (R.prep x) (R.effects B) R.display R.keep μ bin

theorem Protocol.prior (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {bin : Set ℝ}
    (hw : ∀ᵐ t ∂μ, |t| ≤ a) (hd : MeasurableSet bin) (hf : μ (frontier bin) = 0)
    (hp : 0 < μ.real bin) :
    Tendsto (R.conditional β x B μ bin) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ t in bin, prediction s c x B t ∂μ) / μ.real bin)) :=
  Quotient.flag_prior β ρ w (fun h _ => R.valid hs hb h)
    (fun h _ => (R.input_norm h x).trans hx1) (R.calibrated hm hx hx1 hs hb)
    (R.tracks hm hx hx1 hb hi) hw hd hf hp

def Protocol.bin (β : ScaleTT.Frame) (x : Fock.Space) (B : Device) (t r : ℝ) :=
  R.conditional β x B (Pair.History.uniform a) (Icc (t-r) (t+r))

theorem Protocol.interval (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B)
    {l r : ℝ} (hl : -a ≤ l) (hr : r ≤ a) (hlr : l < r) :
    Tendsto (R.conditional β x B (Pair.History.uniform a) (Icc l r)) (𝓝[>] (0:ℝ))
      (𝓝 ((∫ t in Icc l r, prediction s c x B t) / (r-l))) :=
  Quotient.flag_interval β ρ w (fun h _ => R.valid hs hb h)
    (fun h _ => (R.input_norm h x).trans hx1) (R.calibrated hm hx hx1 hs hb)
    (R.tracks hm hx hx1 hb hi) hl hr hlr

theorem Protocol.at_reading (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B)
    {t : ℝ} (ht : |t| < a) :
    Tendsto (fun r => limUnder (𝓝[>] (0:ℝ)) (R.bin β x B t r))
      (𝓝[>] (0:ℝ)) (𝓝 (prediction s c x B t)) :=
  Quotient.flag_shrinking β ρ w (fun h _ => R.valid hs hb h)
    (fun h _ => (R.input_norm h x).trans hx1) (R.calibrated hm hx hx1 hs hb)
    (R.tracks hm hx hx1 hb hi) ht

#print axioms Protocol.prior
#print axioms Protocol.interval
#print axioms Protocol.at_reading

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
