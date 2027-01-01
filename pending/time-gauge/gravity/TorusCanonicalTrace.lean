import TorusCanonicalLines

/-! # Phases measured by transition amplitudes in the neutral Hilbert space -/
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

open Fock (embed ground ground_norm)
open Measurement (align aligned_meter meter_continuous)
variable {ν : ℝ} (L : Line p b ν) (M : Measurement s c a)
variable {Z : Set X} {N : ℕ}

/-- Physical transition from the encoded radiative vacuum. Both states
include the same reference and are neutral. The denominator is a known
nonzero detector coefficient. -/
def Line.trace (N : ℕ) (y : X) (h : ℝ) (β : ScaleTT.Frame) (t : Reading a) : ℂ :=
  ⟪M.state h L.vector, M.probe N p b y h β t (M.state h (embed ground))⟫_ℂ / L.reference y

theorem Line.recover (y : X) {v w : ℂ} (he : ‖v - w * L.reference y‖ < ε * L.sensitivity) :
    ‖v / L.reference y - w‖ < ε := by
  have hn : L.reference y ≠ 0 := norm_pos_iff.mp ((L.reference_norm y).symm ▸ L.pos)
  rw [div_sub' hn,mul_comm (L.reference y) w,norm_div,Line.reference_norm,div_lt_iff₀ L.pos]
  exact he

theorem Line.trace_limit (hc : c ≠ 0) (hn : 1 ≤ N) (hZ : IsCompact Z) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ y ∈ Z, ∀ t : Reading a,
        ‖L.trace M N y h β t - phase (ν * epoch s c t)‖ < ε := by
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let B : Z → Device := fun y => Fock.Bounded.meter N p b 0 y.val
  have hb (y) : ‖B y‖ ≤ Fock.Bounded.meterBound N p b := Fock.Bounded.meter_uniform ..
  have cb (v) : Continuous (fun y => B y v) :=
    (meter_continuous N p b 0 v).comp continuous_subtype_val
  filter_upwards [M.limit hb cb (isCompact_singleton (x := align s c (embed ground)))
      (mul_pos he L.pos)] with h hh β hm y hy t
  have ht := hh β hm _ (mem_singleton _) t ⟨y,hy⟩
  dsimp only [B] at ht
  rw [aligned_meter _ _ _ s t hc] at ht
  apply L.recover
  rw [← L.amplitude hn y,← (M.state h).inner_map_map L.vector
    (Fock.Bounded.meter N p b (epoch s c t) y (embed ground)),← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [LinearIsometry.norm_map,L.unit,one_mul]
  exact ht

#print axioms Line.recover
#print axioms Line.trace_limit

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
