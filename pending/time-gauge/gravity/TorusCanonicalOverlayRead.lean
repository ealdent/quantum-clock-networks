import TorusCanonicalOverlayWeak

/-! # One isometric preparation for all input states and readouts -/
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

theorem elapsed_align (s t : ℝ) (hc : c ≠ 0) (v : Fock.Space) :
    Fock.flow (elapsed s c t) (Measurement.align s c v) = Fock.flow (epoch s c t) v := by
  change Fock.flow (elapsed s c t) (Fock.flow (epoch s c 0) v) = _
  rw [← ContinuousLinearMap.mul_apply,← Fock.flow_law.add,
    show elapsed s c t = epoch s c t - epoch s c 0 from Weyl.elapsed_eq s t hc,sub_add_cancel]

def ArrayClock.load (h : ℝ) (m : ℕ) : Fock.Space →ₗᵢ[ℂ] ↥neutral :=
  (P.measurement.state h).comp
    { toLinearMap := (L.scan.write (displacement m)).toLinearMap
      norm_map' := L.scan.write_norm _ }

def ArrayClock.liveAt (h : ℝ) (m : ℕ) (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) :=
  clockU (atPlanck β h) ρ w t.val (L.load P h m x)

theorem ArrayClock.live_norm (h : ℝ) (m : ℕ) (β : ScaleTT.Frame) (t : Reading a) (x : Fock.Space) :
    ‖L.liveAt P h m β t x‖ = ‖x‖ := by
  rw [ArrayClock.liveAt,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

theorem ArrayClock.follow (hc : c ≠ 0) (m : ℕ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ x ∈ K, ‖x‖ = 1 → ∀ t : Reading a, ∀ B : Device, ‖B‖ ≤ 1 → L.scan.Blind B →
        |ev (L.liveAt P h m β t x) (P.fixed h B).val - responseAt s c x B t| < ε := by
  have hu := hK.image (L.scan.write (displacement m)).continuous
  have hi := hu.image (Measurement.align s c).continuous
  filter_upwards [P.born_uniform hi he] with h hh β hm x hx hx1 t B hb hi
  let y := L.scan.write (displacement m) x
  have hy : ‖Measurement.align s c y‖ = 1 := by
    rw [LinearIsometry.norm_map,L.scan.write_norm,hx1]
  have r := hh β hm _ ⟨y,⟨x,hx,rfl⟩,rfl⟩ hy t B hb
  have e : Apparatus.ideal s c t B (Measurement.align s c y) = responseAt s c x B t := by
    change mean (Fock.flow (elapsed s c t) (Measurement.align s c y)) B = _
    rw [elapsed_align s t hc]
    exact hi (displacement m) (epoch s c t) x
  rw [e] at r
  exact r

#print axioms elapsed_align
#print axioms ArrayClock.live_norm
#print axioms ArrayClock.follow

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
