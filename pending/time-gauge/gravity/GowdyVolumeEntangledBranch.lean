import GowdyVolumeEntangledPacket
import GowdyVolumeEntangledDistance

/-! # The two transported envelopes and their physical factors -/

noncomputable section
namespace ADM.Gowdy.VolumeEntangled
open Filter Set MeasureTheory History VolumeProp VolumeChannel
open ArealFourier (tensor tensor_norm tensor_inner fourier)
open VolumeRotor (separation separation_le le_separation Product tensor_product)
open Weyl (phase W)
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem tensor_linear (f : Weyl.H) (v w : E) (α β : ℂ) :
    tensor f (α • v + β • w) = α • tensor f v + β • tensor f w := by
  apply Lp.ext
  filter_upwards [ArealFourier.tensor_ae f (α • v + β • w),
    Lp.coeFn_add (α • tensor f v) (β • tensor f w), Lp.coeFn_smul α (tensor f v),
    Lp.coeFn_smul β (tensor f w), ArealFourier.tensor_ae f v, ArealFourier.tensor_ae f w]
    with t hu ha hv hw he hj
  rw [hu, ha, Pi.add_apply, hv, hw, Pi.smul_apply, Pi.smul_apply, he, hj, smul_add,
    smul_comm (f t) α, smul_comm (f t) β]

private theorem tensor_smul (f : Weyl.H) (v : E) (c : ℂ) :
    c • tensor f v = tensor (c • f) v := by
  apply Lp.ext
  filter_upwards [ArealFourier.tensor_ae (c • f) v, Lp.coeFn_smul c f,
    Lp.coeFn_smul c (tensor f v), ArealFourier.tensor_ae f v] with t hu ha hv hw
  rw [hu, ha, Pi.smul_apply, hv, Pi.smul_apply, hw, smul_smul, smul_eq_mul]

def envelope (s t d : ℝ) (f : Weyl.H) : Weyl.H :=
  phase (3/4*t*s) • W s 0 (W 0 (d+3/4*t) f)

theorem envelope_norm (s t d : ℝ) (f : Weyl.H) : ‖envelope s t d f‖ = ‖f‖ := by
  rw [envelope, norm_smul, Weyl.phase_norm, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, one_mul]

theorem envelope_orthogonal {d e : ℝ} {f : Weyl.H}
    (h : ⟪W 0 d f, W 0 e f⟫_ℂ = 0) (s t : ℝ) :
    ⟪envelope s t d f, envelope s t e f⟫_ℂ = 0 := by
  rw [envelope, envelope, inner_smul_left, inner_smul_right,
    LinearIsometryEquiv.inner_map_map, common_offset, h, mul_zero, mul_zero]

variable [CompleteSpace E]

theorem restored (A : Model E) (v : E) (s t d : ℝ) (f : Weyl.H) :
    shift s (target A v s t d f) = tensor (envelope s t d f) (U A s 0 t v) := by
  rw [target, map_smul, ← ArealFree.W_shift, ArealFourier.W_tensor, tensor_smul, envelope]

theorem evolved_linear (A : Model E) (v w : E) (s t : ℝ) (f : Weyl.H) (α β : ℂ) :
    evolved A (α • v + β • w) s t f =
      α • evolved A v s t f + β • evolved A w s t f := by
  simp only [evolved, tensor_linear, map_add, map_smul]

theorem evolved_norm (A : Model E) (v : E) (s t : ℝ) (f : Weyl.H) :
    ‖evolved A v s t f‖ = ‖f‖ * ‖v‖ := by
  rw [evolved, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, tensor_norm]

theorem evolved_inner (A : Model E) (v w : E) (s t : ℝ) {f : Weyl.H} (hf : ‖f‖ = 1) :
    ⟪evolved A v s t f, evolved A w s t f⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [evolved, evolved, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    tensor_inner, inner_self_eq_norm_sq_to_K, hf]
  simp

theorem fourier_separation (X : Kin E) : separation (fourier X) = separation X := by
  apply le_antisymm <;> apply le_separation
  · intro Y hY
    have he := separation_le (fourier X) (VolumeChannel.fourier_product hY)
    rw [← map_sub, LinearIsometryEquiv.norm_map] at he
    exact he
  intro Y hY
  have hp : Product (fourier.symm Y) := by
    obtain ⟨f, v, rfl⟩ := hY
    rw [ArealFourier.inverse_tensor]
    exact tensor_product _ _
  refine (separation_le X hp).trans_eq ?_
  rw [← fourier.norm_map (X - fourier.symm Y), map_sub, LinearIsometryEquiv.apply_symm_apply]

theorem slice_separation (A : Model E) (v : E) (s t : ℝ) (f : Weyl.H) :
    separation (VolumeFlow.slice A t (shift s (tensor f v))) = separation (evolved A v s t f) :=
  fourier_separation (evolved A v s t f)

#print axioms tensor_linear
#print axioms envelope
#print axioms envelope_norm
#print axioms envelope_orthogonal
#print axioms restored
#print axioms evolved_linear
#print axioms evolved_norm
#print axioms evolved_inner
#print axioms fourier_separation
#print axioms slice_separation

end ADM.Gowdy.VolumeEntangled
