import TorusCanonicalProtocolMarginal
import TorusCanonicalConditional

/-! # Clock and signal on the same group-averaged history -/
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

theorem Protocol.count_limit :
    Tendsto (fun h => (R.steps h:ℝ)) (𝓝[>] 0) atTop :=
  tendsto_natCast_atTop_atTop.comp R.grows

theorem Protocol.calibrated (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) :
    Quotient.Calibrated β ρ w (R.prep x) (R.effects B) R.display := by
  intro ε he q hq
  have ht : Tendsto (fun h => (20 * L.gain)^2 / ((R.steps h:ℝ) * ε^2) +
      20 / (R.steps h:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h₁ := R.count_limit.atTop_mul_const (sq_pos_of_pos he)
    simpa only [zero_add] using
      ((tendsto_const_nhds (x:=(20 * L.gain)^2)).div_atTop h₁).add
        ((tendsto_const_nhds (x:=(20:ℝ))).div_atTop R.count_limit)
  filter_upwards [R.steady,R.grows.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds hq)] with h hu hn hh t
  exact (R.bad_finite hu hm hx hx1 hs hb t hn he).trans_lt hh

theorem Protocol.tracks (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B) :
    Quotient.TracksFlag β ρ w (R.prep x) (R.effects B) R.keep (prediction s c x B) := by
  intro ε he
  have ht := (tendsto_const_nhds (x:=(41:ℝ))).div_atTop R.count_limit
  filter_upwards [R.steady,R.clear,R.grows.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds he)] with h hu hg hn hh t
  exact (R.flag_finite hu hg hm hx hx1 hb hi t hn).trans_lt hh

theorem Protocol.relational (hm : Pair.Matched s β) (hx : x ∈ K) (hx1 : ‖x‖ = 1)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) :
    Quotient.Relational β ρ w (R.prep x) (R.effects B) R.display :=
  Quotient.relational β ρ w (fun h _ => R.valid hs hb h)
    (fun h _ => (R.input_norm h x).trans hx1) (R.calibrated hm hx hx1 hs hb)

#print axioms Protocol.count_limit
#print axioms Protocol.calibrated
#print axioms Protocol.tracks
#print axioms Protocol.relational

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
