import TorusCanonicalModeGeometry
import TorusCanonicalProtocolWitness

/-! # Recover the gravitational qubit from frequency data at a clock display -/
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


def bits (β : ScaleTT.Frame) (u : ℂ × ℂ) (t : ℝ) (y : X) (h : ℝ) : ℂ :=
  fromPair
    (R.read β (state G.line u) (realMeter q G.component y G.strength) t h)
    (R.read β (state G.line u) (meter q G.component y G.strength) t h)

theorem fromPair_cont : Continuous (fun r : ℝ × ℝ => fromPair r.1 r.2) := by
  unfold fromPair
  fun_prop

theorem bits_limit (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) {y : X} (hy : SilentShift L.scan y) :
    Tendsto (bits R β u t y) (𝓝[>] (0:ℝ)) (𝓝 (G.target s c t u y)) := by
  have hx : state G.line u ∈ family G.line := ⟨u,hu,rfl⟩
  have hn := family_unit G.line hx
  have hr := R.point hm hx hn (real_self q G.component y G.strength)
    (real_norm ..) (real_blind hy q G.component G.strength) ht
  have hi := R.point hm hx hn (meter_self q G.component y G.strength)
    (meter_norm ..) (independent hy q G.component G.strength) ht
  have hl := (fromPair_cont.tendsto (_, _)).comp (hr.prodMk_nhds hi)
  exact hl

def reconstruct (β : ScaleTT.Frame) (u : ℂ × ℂ) (t h : ℝ) :=
  G.decode (bits R β u t G.point h) (bits R β u t (G.point+G.point) h)

theorem reconstruct_limit (hm : Pair.Matched s β) {u : ℂ × ℂ} (hu : u ∈ amplitudes)
    {t : ℝ} (ht : |t| < a) :
    Tendsto (reconstruct R β u t) (𝓝[>] (0:ℝ)) (𝓝 (densityAt 1 s c t u)) := by
  have hc : Continuous (fun z : ℂ × ℂ => G.decode z.1 z.2) := by
    unfold Geometry.decode decodeReadings
    exact (decode_cont _ _).comp
      (f:=fun z : ℂ × ℂ => (z.1 / baseline q G.component G.point G.strength,
        z.2 / baseline q G.component (G.point+G.point) G.strength)) (by fun_prop)
  rw [← G.recovers hu s c t]
  have hl := (bits_limit (G:=G) R hm hu ht G.quiet).prodMk_nhds
    (bits_limit (G:=G) R hm hu ht G.quiet.double)
  have h := (hc.tendsto (G.target s c t u G.point,G.target s c t u (G.point+G.point))).comp hl
  exact h

#print axioms fromPair_cont
#print axioms bits_limit
#print axioms reconstruct_limit

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
