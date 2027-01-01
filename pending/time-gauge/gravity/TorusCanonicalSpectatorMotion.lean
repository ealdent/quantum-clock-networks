import TorusCanonicalSpectatorResponse

/-! # A phase choice with strictly nonzero launch slope on either branch -/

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

variable {q : Profile δ'} {d : Slot} (F : Line q d 1) {B : Device}

/-- The input phase can be chosen at preparation, before the readout is made. -/
def launch (B : Device) (s c : ℝ) := qubit F B (epoch s c 0 + π/2)

theorem launch_unit (h : transition F B ≠ 0) (s c : ℝ) : ‖launch F B s c‖ = 1 :=
  qubit_unit F h _

theorem launch_signal (hs : IsSelfAdjoint B) (h : transition F B ≠ 0) (s c t : ℝ) :
    responseAt s c (launch F B s c) B t =
      center F B + ‖transition F B‖ * Real.sin (epoch s c t - epoch s c 0) := by
  rw [launch,qubit_response F hs h,one_mul,← sub_sub,Real.cos_sub_pi_div_two]

theorem launch_slope (hs : IsSelfAdjoint B) (h : transition F B ≠ 0) (s : ℝ) (hc : c ≠ 0) :
    HasDerivAt (responseAt s c (launch F B s c) B) (‖transition F B‖ * speed s c) 0 := by
  have hg : HasDerivAt (fun t : ℝ => epoch s c t - epoch s c 0) (speed s c) 0 := by
    simp_rw [gap_eq s 0 _ hc]
    apply (((hasDerivAt_id' (0:ℝ)).neg.exp.const_sub (Real.exp (-0))).const_mul
      (speed s c)).congr_deriv
    simp
  rw [show responseAt s c (launch F B s c) B = _ from funext (launch_signal F hs h s c)]
  apply ((hg.sin.const_mul ‖transition F B‖).const_add (center F B)).congr_deriv
  simp

private theorem slope_ne {f : ℝ → ℝ} {l : ℝ} (hd : HasDerivAt f l 0) (hn : l ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, f t ≠ f 0 := by
  have ht := hd.tendsto_nhdsNE hn
  exact ht.eventually self_mem_nhdsWithin

theorem changes (hs : IsSelfAdjoint B) (h : transition F B ≠ 0) (s : ℝ) (hc : c ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, responseAt s c (launch F B s c) B t ≠
      responseAt s c (launch F B s c) B 0 :=
  slope_ne (launch_slope F hs h s hc) (mul_ne_zero (norm_ne_zero_iff.mpr h) (speed_ne s hc))

theorem nonconstant (hs : IsSelfAdjoint B) (h : transition F B ≠ 0) (s : ℝ)
    (hc : c ≠ 0) (ha : 0 < a) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ responseAt s c (launch F B s c) B t ≠
      responseAt s c (launch F B s c) B 0 := by
  refine Filter.Eventually.exists (f:=𝓝[>] (0:ℝ)) ?_
  filter_upwards [Ioo_mem_nhdsGT ha,(changes F hs h s hc).filter_mono (nhdsGT_le_nhdsNE _)]
    with t ht hne
  exact ⟨ht.1,ht.2,hne⟩

#print axioms launch_unit
#print axioms launch_signal
#print axioms launch_slope
#print axioms changes
#print axioms nonconstant

end ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator
