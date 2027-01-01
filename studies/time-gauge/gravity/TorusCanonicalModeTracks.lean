import TorusCanonicalModeStability

/-! # The finite code on the physical clock history -/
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
variable {B : Device} {u : ℂ × ℂ}

theorem tracks (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B) :
    Quotient.TracksFlag β ρ w (prepare R u) (R.effects B) R.keep (prediction s c (state G.line u) B) := by
  intro ε he
  have hx : state G.line u ∈ family G.line := ⟨u,hu,rfl⟩
  have ht := (tendsto_const_nhds (x:=(4:ℝ))).div_atTop R.count_limit
  filter_upwards [R.tracks hm hx (family_unit G.line hx) hb hi (ε/2) (by positivity),
    R.order,R.grows.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (half_pos he))] with h hh ho hn hv t
  have hd := event_difference R hu hs hb t hn ho.1 (Finset.univ.filter (R.keep h)) β
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hd.trans_lt hv) (hh t)).trans_eq (add_halves ε))

theorem calibrated (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) :
    Quotient.Calibrated β ρ w (prepare R u) (R.effects B) R.display := by
  intro ε he q hq
  have ht : Tendsto (fun h => (20 * L.gain)^2 / ((R.steps h:ℝ) * ε^2) +
      24 / (R.steps h:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x:=(20 * L.gain)^2)).div_atTop
        (R.count_limit.atTop_mul_const (sq_pos_of_pos he))).add
        ((tendsto_const_nhds (x:=(24:ℝ))).div_atTop R.count_limit)
  filter_upwards [tail R hm hu hs hb,ht.eventually (gt_mem_nhds hq)] with h ht' hh t
  exact (ht' t ε he).trans_lt hh

theorem relational (hm : Pair.Matched s β) (hu : u ∈ amplitudes)
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) :
    Quotient.Relational β ρ w (prepare R u) (R.effects B) R.display :=
  Quotient.relational β ρ w (fun h _ => R.valid hs hb h) (fun h _ => normalized R hu h)
    (calibrated R hm hu hs hb)

#print axioms tracks
#print axioms calibrated
#print axioms relational

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
