import GowdyVolumeUVReverseBase

/-! # Phase telescoping and a measured bound on a product with vacuum projections -/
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

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ}

/-- Apply the implementer after cancelling the phase-corrected tower.
This constructs a square-integrable endpoint envelope without a
measurability hypothesis on the chosen phase representatives. -/
theorem Realizes.endpoint (h : Realizes U L) (a b : ℝ) (f : Weyl.H) :
    ∃ g : Weyl.H, ‖g‖ = ‖f‖ ∧ ∀ᵐ k : ℝ,
      g k = (L b k * conj (L a k)) * f k ∧ ‖g k‖ = ‖f k‖ := by
  let y : State := flow (fun _ => 0) b a (tensor f Ω)
  let x : State := U a b y
  let g := VolumeUVGain.envelope Ω x
  have hg : ∀ᵐ k : ℝ,
      g k = (L b k * conj (L a k)) * f k ∧ ‖g k‖ = ‖f k‖ := by
    filter_upwards [VolumeUVGain.envelope_ae Ω x,h.action a b y,h.unit_pair a b,
      flow_ae (fun _ => 0) b a (tensor f Ω),tensor_ae f Ω] with k he hxy hu hy hf
    have heq : g k = (L b k * conj (L a k)) * f k := by
      unfold g
      rw [he]
      unfold x
      rw [hxy]
      unfold y
      rw [hy,sub_zero,mul_zero,phase_zero,one_smul,tower_comp,tower_self,hf,smul_smul,
        project_inner vacuum_unit]
    exact ⟨heq,by rw [heq,norm_mul,hu,one_mul]⟩
  refine ⟨g,le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_),hg⟩
  · exact hg.mono fun _ h' => h'.2.le
  · exact hg.mono fun _ h' => h'.2.ge

variable {f g : Weyl.H} {C K T A : ℝ} {m n : ℕ}

theorem Realizes.compressed_lower (h : Realizes U L) (hC : 0 ≤ C)
    (hs : Step (fromTime U A) Ω K C (fun t => primitive (A+t)) «partial» (fun t => L (A+t)))
    (hf : ∀ᵐ k : ℝ, K < |k| → f k = 0)
    (hg : ‖g‖ = 1) (he : ∀ᵐ k : ℝ, g k = L (A+T) k * conj (L (A+0) k) * f k ∧ ‖g k‖ = ‖f k‖)
    (hm : 0 < m) (hn : n ≤ m) (ht : (n:ℝ)/m = T) (c : ℝ) :
    cdf (tensor g Ω) (c + delta (A+0) (A+T) * «partial» m) ≤
      cdf (compressed (fromTime U A) Ω m n (tensor f Ω)) c + 2 * ((n:ℝ)*C/m) := by
  have hx := VolumeUVZeno.compressed_error_ae (U := fromTime U A)
    (L := fun t => L (A+t)) vacuum_unit hC (fun t => h.unit (A+t))
    (fun a b => h.locality.norm_ae (A+a) (A+b)) hs hm hn hf
  rw [← sub_neg_eq_add]
  refine VolumeUVDetector.lower vacuum_unit hg (by positivity) ?_ c
  filter_upwards [hx,he] with k h₁ h₂
  rw [ht,factor,← delta_eq] at h₁
  rw [h₂.2,h₂.1,mul_neg,mul_left_comm (phase _),← mul_assoc]
  exact h₁

#print axioms Realizes.endpoint
#print axioms Realizes.compressed_lower

end ADM.Gowdy.VolumeUV
