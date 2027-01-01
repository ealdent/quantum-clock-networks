import GowdyVolumeBandTestBase

/-! # One scalar probe valid for every fibre vector

Only the inverse Fourier envelope is truncated. Carrier translation
and the reciprocal phase are then applied exactly, so neither choice
affects the required width of the band. -/
noncomputable section
namespace ADM.Gowdy.VolumeBandTest
open History MeasureTheory Set ArealWindow
open ArealFourier (tensor tensor_ae tensor_norm tensor_sub)
open VolumeSequence (encode)
open VolumeSubtract (run run_ae)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem tensor_shift (s : ℝ) (f : Weyl.H) (v : E) :
    tensor (shift s f) v = shift s (tensor f v) := by
  apply Lp.ext
  filter_upwards [tensor_ae (shift s f) v,shift_ae s f,shift_ae s (tensor f v),
    Weyl.shift_ae s (tensor_ae f v)] with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]

variable [CompleteSpace E]

theorem tensor_run (q : ℝ) (f : Weyl.H) (v : E) :
    tensor (run q f) v = run q (tensor f v) := by
  apply Lp.ext
  filter_upwards [tensor_ae (run q f) v,run_ae q f,run_ae q (tensor f v),tensor_ae f v]
    with k h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,smul_smul,smul_eq_mul]

theorem error_eq (s q : ℝ) (g z : Weyl.H) (v : E) :
    ‖tensor (run q (shift s z)) v - run q (encode s v g)‖ =
      ‖z - Weyl.fourier.symm g‖ * ‖v‖ := by
  rw [tensor_run,tensor_shift,encode,← map_sub,LinearIsometryEquiv.norm_map,
    ← map_sub,LinearIsometryEquiv.norm_map,← tensor_sub,tensor_norm]

end

theorem approximate (g : Weyl.H) (hg : ‖g‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ s q : ℝ, ∃ f : Weyl.H, ‖f‖ = 1 ∧ InBand s R f ∧
      ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (v : E), ‖v‖ = 1 → ‖tensor f v - run q (encode s v g)‖ < ε := by
  obtain ⟨R,hR,z,hz,hb,he⟩ := truncate (Weyl.fourier.symm g)
    ((Weyl.fourier.symm.norm_map g).trans hg) hε
  refine ⟨R,hR,fun s q => ⟨run q (shift s z),?_,(hb.translate s).reciprocal q,?_⟩⟩
  · rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,hz]
  · intro E _ _ _ v hv
    rwa [error_eq,hv,mul_one]

#print axioms tensor_shift
#print axioms tensor_run
#print axioms error_eq
#print axioms approximate

end ADM.Gowdy.VolumeBandTest
