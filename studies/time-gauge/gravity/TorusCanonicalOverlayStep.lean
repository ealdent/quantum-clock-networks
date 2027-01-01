import TorusCanonicalOverlayRead

/-! # Resolution and disturbance for a common family of quantum signals -/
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

theorem ArrayClock.overlay_step (k : ℕ) (h : ℝ) (m : ℕ) (β : ScaleTT.Frame) (t : Reading a)
    (x : Fock.Space) (i : Chip) :
    ‖L.operators P h k m i (L.liveAt P h m β t x) -
      amplitude (L.expectation t) i • L.liveAt P h m β t x‖ ≤
    P.measurement.fireGap k p b (L.site i.1) h β t (L.strike m)
      (L.scan.write (displacement m) x) +
    ‖localUnitary p b (L.strike m) (epoch s c t) (L.site i.1) x - x‖ := by
  let y := L.scan.write (displacement m) x
  refine (sampler_approx (station P p b L.site k h (L.strike m)) _ _ _).trans ?_
  rw [ArrayClock.liveAt,station,pull_norm,← P.fire_eq]
  change ‖P.measurement.fire k p b (L.site i.1) h β t (L.strike m)
    (P.measurement.state h y) - phase (L.expectation t i.1) • P.measurement.state h y‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (P.measurement.state h (localUnitary p b (L.strike m) (epoch s c t) (L.site i.1) y))
    _).trans (add_le_add le_rfl ?_)
  have he : L.strike m * displacement m = L.strength :=
    div_mul_cancel₀ _ (displacement_pos m).ne'
  rw [← map_smul,← map_sub,LinearIsometry.norm_map]
  have hd := L.scan.write_gap (L.strike m) (displacement m) (epoch s c t) (L.site i.1) x
  rw [he] at hd
  exact hd.le

def ArrayClock.Steady (K : Set Fock.Space) (h : ℝ) (k m n : ℕ) :=
  ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K, ∀ t : Reading a, ∀ i,
    ‖L.operators P h k m i (L.liveAt P h m β t x) -
      amplitude (L.expectation t) i • L.liveAt P h m β t x‖ ≤ 2 / displacement n

def ArrayClock.Clear (K : Set Fock.Space) (h : ℝ) (m n : ℕ) :=
  ∀ β : ScaleTT.Frame, Pair.Matched s β →
    ∀ x ∈ K, ‖x‖ = 1 → ∀ t : Reading a, ∀ B : Device, ‖B‖ ≤ 1 → L.scan.Blind B →
      |ev (L.liveAt P h m β t x) (P.fixed h B).val - responseAt s c x B t| < 1 / displacement n

theorem ArrayClock.resolve_overlay (hc : c ≠ 0) (hK : IsCompact K) (n : ℕ) :
    ∃ m ≥ n, ∃ k ≥ m, ∀ᶠ h : ℝ in 𝓝[>] 0, L.Steady P K h k m n ∧ L.Clear P K h m n := by
  have he := one_div_pos.mpr (displacement_pos n)
  obtain ⟨m,hm,hw⟩ := ((eventually_ge_atTop n).and (L.weak hK he)).exists
  have hi := hK.image (L.scan.write (displacement m)).continuous
  have ha := P.measurement.fire_limit p b |L.strike m| hc (Set.finite_range L.site).isCompact hi he
  obtain ⟨k,hk,hh⟩ := ((eventually_ge_atTop m).and ha).exists
  refine ⟨m,hm,k,hk,?_⟩
  filter_upwards [hh,L.follow P hc m hK he] with h hf hr
  refine ⟨?_,hr⟩
  intro β hb x hx t i
  refine (L.overlay_step P k h m β t x i).trans ?_
  have ht := hf β hb _ ⟨x,hx,rfl⟩ t _ ⟨i.1,rfl⟩ _ (le_refl |L.strike m|)
  exact (add_le_add ht.le (hw x hx t i.1).le).trans_eq (by ring)

#print axioms ArrayClock.overlay_step
#print axioms ArrayClock.resolve_overlay

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
