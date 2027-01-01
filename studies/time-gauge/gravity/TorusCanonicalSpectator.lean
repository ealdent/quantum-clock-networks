import TorusCanonicalSpectatorFamily
import SliceWeylProbe

/-! # Independent local tidal readout for a two-line gravitational clock -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
open Filter Set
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

/-- Arbitrarily short differential probe for the given two-mode clock.
The contraction is insensitive to all driver amplitudes, on all input states. -/
theorem exists_local (S : Scan p b) (q : Profile δ') (hr : 0 < radius) :
    ∃ (y : X) (d : Slot) (l : ℝ) (F : Line q d 1), ‖y‖ < radius ∧ 0 < l ∧
      F.mode.1 ≠ S.first.mode.1 ∧ F.mode.1 ≠ S.second.mode.1 ∧
      IsSelfAdjoint (meter q d y l) ∧ ‖meter q d y l‖ ≤ 1 ∧ S.Blind (meter q d y l) ∧
      transition F (meter q d y l) ≠ 0 := by
  obtain ⟨y,d,F,hy,hy',h₁,h₂,hf⟩ := separate_line S q hr
  have he : ∀ᶠ l : ℝ in 𝓝[>] 0, 0 < l ∧ transition F (meter q d y l) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin,(transition_ne F hf).filter_mono (nhdsGT_le_nhdsNE _)] with l hl hne
    exact ⟨hl,hne⟩
  obtain ⟨l,hl,hne⟩ := he.exists
  exact ⟨y,d,l,F,hy,hl,h₁,h₂,meter_self q d y l,meter_norm q d y l,independent hy' q d l,hne⟩

/-- A single array, a single signal meter and a compact family of unit inputs.
One preparable phase gives a nonconstant time-dependent signal. -/
theorem patch (p : Profile δ) (b : Slot) (q : Profile δ') (s : ℝ) (hc : c ≠ 0)
    (ha : 0 < a) (hr : 0 < radius) :
    ∃ (L : ArrayClock p b s c a) (y : X) (d : Slot) (l : ℝ) (F : Line q d 1),
      (∀ i, ‖L.site i‖ < radius) ∧ ‖y‖ < radius ∧ 0 < l ∧
      F.mode.1 ≠ L.scan.first.mode.1 ∧ F.mode.1 ≠ L.scan.second.mode.1 ∧
      let B := meter q d y l
      IsSelfAdjoint B ∧ ‖B‖ ≤ 1 ∧ L.scan.Blind B ∧ transition F B ≠ 0 ∧
      IsCompact (family F) ∧ (∀ x ∈ family F, ‖x‖ = 1) ∧
      launch F B s c ∈ family F ∧ ‖launch F B s c‖ = 1 ∧
      ∃ t : ℝ, 0 < t ∧ t < a ∧ responseAt s c (launch F B s c) B t ≠
        responseAt s c (launch F B s c) B 0 := by
  obtain ⟨L,hl⟩ := array_exists p b s hc ha.le hr
  obtain ⟨y,d,l,F,hy,hl',h₁,h₂,hs,hn,hi,hf⟩ := exists_local L.scan q hr
  exact ⟨L,y,d,l,F,hl,hy,hl',h₁,h₂,hs,hn,hi,hf,family_compact F,
    fun _ hx => family_unit F hx,qubit_mem F hf _,launch_unit F hf s c,
    nonconstant F hs hf s hc ha⟩

open ADM.Slice.LocalAction.Torus (chord chord_triangle)
open ADM.Slice.WaveSharp (CircleT)

/-- A small enough profile puts the whole smearing inside the patch, including
all five array sites and both signal sites if applied to the witnesses of patch. -/
theorem patch_support (q : Profile δ') (hδ : δ' ≤ radius/2) {y x : X}
    (hy : ‖y‖ < radius) (hx : radius ≤ chord x 0) :
    q.probe3 (fun i => ((x i - y i : ℝ) : CircleT)) = 0 := by
  have h : chord y 0 ≤ ‖y‖ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖y‖ / 2)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_sin_le_abs.trans ?_
    rw [Pi.zero_apply,sub_zero,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (norm_le_pi_norm y i) (by norm_num)
  exact q.probe3_support (by linarith [chord_triangle x y 0])

/-- A pair of orthogonal qubit inputs with equal launch signals develops
different readings at every sufficiently small nonzero time. -/
theorem distinct {q : Profile δ'} {d : Slot} (F : Line q d 1) {B : Device}
    (hs : IsSelfAdjoint B) (h : transition F B ≠ 0) (s : ℝ) (hc : c ≠ 0) :
    ∃ x ∈ family F, ⟪launch F B s c,x⟫_ℂ = 0 ∧
      responseAt s c (launch F B s c) B 0 = responseAt s c x B 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ), responseAt s c (launch F B s c) B t ≠ responseAt s c x B t := by
  let r := epoch s c 0 + π/2
  let x := qubit F B (r+π)
  have ho (t : ℝ) : responseAt s c (launch F B s c) B t + responseAt s c x B t =
      2 * center F B := opposite F hs h s c r t
  have hz : responseAt s c (launch F B s c) B 0 = center F B := by
    rw [launch_signal F hs h,sub_self,Real.sin_zero,mul_zero,add_zero]
  refine ⟨x,qubit_mem F h _,qubit_orthogonal F h r,by linarith [ho 0],?_⟩
  filter_upwards [changes F hs h s hc] with t ht
  exact fun he => ht (by linarith [ho t])

#print axioms patch_support
#print axioms distinct
#print axioms exists_local
#print axioms patch

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
