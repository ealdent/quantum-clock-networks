import TorusCanonicalProtocolStable
import TorusCanonicalSpectator

/-! # Two initially indistinguishable signals separate at a later clock display -/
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

open Spectator (family family_unit)
variable (P L) {δ' : ℝ} {q : Profile δ'} {d : Slot}

/-- For one fixed detector, two orthogonal signal inputs with identical
    response at launch separate at all sufficiently close later readings. -/
theorem separate_inputs {β : ScaleTT.Frame} (hm : Pair.Matched s β) (hc : c ≠ 0)
    {L : ArrayClock p b s c a} {F : Line q d 1} (T : Protocol P L (family F))
    (hs : IsSelfAdjoint B) (hb : ‖B‖ ≤ 1) (hi : L.scan.Blind B) (ht : Spectator.transition F B ≠ 0) :
    ∃ x ∈ family F, ∃ y ∈ family F, ⟪x,y⟫_ℂ = 0 ∧
      (Tendsto (fun h => T.read β x B 0 h - T.read β y B 0 h) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ᶠ t : ℝ in 𝓝[≠] 0, ∃ e : ℝ, 0 < e ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
        e < |T.read β x B t h - T.read β y B t h| := by
  let x := Spectator.launch F B s c
  have hx : x ∈ family F := Spectator.qubit_mem F ht _
  obtain ⟨y,hy,hxy,hstart,hne⟩ := Spectator.distinct F hs ht s hc
  have go {t : ℝ} (ha : |t| < a) := (T.point hm hx (family_unit F hx) hs hb hi ha).sub
    (T.point hm hy (family_unit F hy) hs hb hi ha)
  refine ⟨x,hx,y,hy,hxy,?_,?_⟩
  · have g : prediction s c x B 0 = prediction s c y B 0 := by
      rw [prediction,prediction,hstart]
    have h := go (t:=0) (by simpa using w.pos)
    rwa [g,sub_self] at h
  have hw : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t| < a :=
    (continuous_abs.continuousWithinAt.eventually (gt_mem_nhds (by simpa using w.pos)))
  filter_upwards [hw,hne] with t ht' hn
  have he : prediction s c x B t - prediction s c y B t ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    unfold prediction
    intro h
    apply hn
    exact add_left_cancel (mul_left_cancel₀ (by norm_num : (1/2:ℝ) ≠ 0) h)
  have he' := abs_pos.mpr he
  exact ⟨_,half_pos he',(go ht').abs.eventually (lt_mem_nhds (half_lt_self he'))⟩

#print axioms separate_inputs

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
