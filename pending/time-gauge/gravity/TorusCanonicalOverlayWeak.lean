import TorusCanonicalOverlay

/-! # The weak pulse limit on any compact family of signals -/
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

theorem displacement_grows : Tendsto displacement atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h

theorem ArrayClock.strike_small : Tendsto L.strike atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop displacement_grows


theorem small_compact {T : Type} [TopologicalSpace T] {l : ℕ → ℝ} (hl : Tendsto l atTop (𝓝 0))
    {Z : Set T} (hz : IsCompact Z) {F : ℝ × T → ℝ}
    (hf : Continuous F) (h0 : ∀ z, F (0,z) = 0) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ z ∈ Z, F (l m,z) < ε := by
  have hx : ({0} : Set ℝ) ×ˢ Z ⊆ F ⁻¹' Iio ε := by
    rintro ⟨w,z⟩ ⟨(rfl : w = 0),_⟩
    exact (h0 z).trans_lt he
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton hz
    (isOpen_Iio.preimage hf) hx
  filter_upwards [hl.eventually (hU.eventually_mem (singleton_subset_iff.mp hu))]
    with m hm z hz'
  exact hUV (mk_mem_prod hm (hv hz'))

theorem ArrayClock.weak (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ K, ∀ t : Reading a, ∀ i,
      ‖localUnitary p b (L.strike m) (epoch s c t) (L.site i) x - x‖ < ε := by
  let T := epoch s c '' Icc (-a) a
  have hT : IsCompact T := isCompact_Icc.image (Kick.epoch_continuous s c)
  let F (q : ℝ × ℝ × X × Fock.Space) :=
    ‖localUnitary p b q.1 q.2.1 q.2.2.1 q.2.2.2 - q.2.2.2‖
  have hs : Continuous (fun q : ℝ × ℝ × X × Fock.Space => q.2.2.2) := by fun_prop
  have hf : Continuous F := ((Fock.Pulse.localUnitary_joint p b).sub hs).norm
  have h0 (z : ℝ × X × Fock.Space) : F (0,z) = 0 := by
    rcases z with ⟨t,y,v⟩
    simp only [F,localUnitary,Fock.Pulse.U_zero,ContinuousLinearMap.one_apply,sub_self,norm_zero]
  filter_upwards [small_compact L.strike_small
    (hT.prod ((Set.finite_range L.site).isCompact.prod hK)) hf h0 he] with m hm x hx t i
  exact hm (epoch s c t,L.site i,x) ⟨⟨t,abs_le.mp t.property,rfl⟩,⟨i,rfl⟩,hx⟩

#print axioms small_compact
#print axioms displacement_grows
#print axioms ArrayClock.strike_small
#print axioms ArrayClock.weak

end Spectrum

end ADM.Quantum.Osgood.Quadratic.Canonical
