import TorusCanonicalProtocolLaw
import TorusCanonicalShrinking

/-! # One joint limit for the internal clock and its independent signal -/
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

variable {β : ScaleTT.Frame}

def Protocol.binMass (β : ScaleTT.Frame) (x : Fock.Space) (B : Device) (t r h : ℝ) :=
  Quotient.selected β ρ w (R.prep x) (R.effects B) (Pair.History.uniform a) h
    (Quotient.outputs R.display (Icc (t-r) (t+r)) h)

theorem Protocol.tail (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Quotient.TailAt β ρ w (R.prep x) (R.effects B) R.display h
      (R.steps h) ((20 * L.gain)^2) 20 := by
  filter_upwards [R.steady,R.grows.eventually (eventually_gt_atTop 0)] with h ht hn t ε he
  exact R.bad_finite ht hm hx hx1 hs hb t hn he

theorem Protocol.simultaneous (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 0))
    (hnr : Tendsto (fun h => Real.sqrt (R.steps h) * r h) (𝓝[>] (0:ℝ)) atTop)
    {t : ℝ} (ht : |t| < a) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, 0 < R.binMass β x B t (r h) h) ∧
    Tendsto (fun h => R.bin β x B t (r h) h) (𝓝[>] (0:ℝ)) (𝓝 (prediction s c x B t)) :=
  Quotient.flag_simultaneous β ρ w (fun h _ => R.valid hs hb h)
    (fun h _ => (R.input_norm h x).trans hx1) (R.tracks hm hx hx1 hb hi)
    (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 20) (R.tail hm hx hx1 hs hb)
    R.count_limit hr hnr ht

#print axioms Protocol.tail
#print axioms Protocol.simultaneous

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
