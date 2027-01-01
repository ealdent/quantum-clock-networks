import GowdyVolumeUVInferRead
import GowdyVolumeUVLaw
import GowdyVolumeUVOnly

/-! # Recover momentum density from cross-time radiation matrix elements -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)
open VolumeUVZeno (compressed factor Step Locality project_inner)
open VolumeUVCdf (cdf_shift cdf_top cdf_bot)
open Product (site)
open ArealFree (lift)
open VolumeUVComm (tensor_exists)

variable {U : ℝ → ℝ → Op State}

theorem Propagates.recover (h : Propagates U) (p : ℝ) (f : Weyl.H) :
    Tendsto (fun n => ⟪tensor f (excite n Ω),readProbe U p n (tensor f Ω)⟫_ℂ) atTop
      (𝓝 (∫ k : ℝ, phase (p/k) * (‖f k‖ : ℂ)^2)) :=
  VolumeUVLaw.matrix_limit (A := readProbe U p) (V := fun n => excite n Ω)
    (f := f) (Ω := Ω) (p := p) excite_norm (h.read_limit p f) (h.read_norm p f)

theorem Propagates.envelope_norm (h : Propagates U) {t : ℝ} {f g : Weyl.H}
    (he : ∀ v : Radiation, difference U t (tensor f v) = tensor g v) :
    ∀ᵐ k : ℝ, ‖f k‖ = ‖g k‖ := by
  apply VolumeUVLaw.norm_eq
  intro p
  apply tendsto_nhds_unique (h.recover p f)
  exact (h.recover p g).congr (fun n => (h.equal_tests he p n).symm)

theorem Propagates.relative (h : Propagates U) (t : ℝ) :
    ∃ L : ℝ → ℂ, (∀ᵐ k : ℝ, ‖L k‖ = 1) ∧
      ∀ x : State, ∀ᵐ k : ℝ, difference U t x k = L k • x k := by
  have ht : ∀ f : Weyl.H, ∃ g : Weyl.H, difference U t (tensor f Ω) = tensor g Ω ∧
      ∀ᵐ k : ℝ, ‖f k‖ = ‖g k‖ := by
    intro f
    obtain ⟨g,he⟩ := h.envelope t f
    exact ⟨g,he Ω,h.envelope_norm he⟩
  obtain ⟨L,hu,he⟩ := VolumeUVOnly.phase_vacuum vacuum_unit ht
  exact ⟨L,hu,VolumeUVComm.extend (W := probe) probes_total (h.site_commutes t)
    vacuum_unit he⟩

#print axioms Propagates.recover
#print axioms Propagates.envelope_norm
#print axioms Propagates.relative

end ADM.Gowdy.VolumeUV
