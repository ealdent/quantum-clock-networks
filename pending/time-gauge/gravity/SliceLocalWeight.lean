import SliceLocalWeightFreeze

/-! # Pointwise coefficient tests for generators with event-dependent effects -/
noncomputable section
namespace ADM.Slice.LocalWeight
open Pair Filter
open Sample.Binary (site inclined probe)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : ι → Frame} {i₀ : ι} {R : Surface} {h : ℝ} {P : V → ι → Op E}
  {B : V → Op E} {k : Fin 3}

variable {K L : Module.End ℂ (Dom F i₀ E)} {Φ Ψ : Dom F i₀ E}

/-- Difference between the actual commutator and the prescribed raised
term, at the affine probe. The latter uses the weights at the probe event. -/
def residual (T : Accuracy.Test F) (P : V → ι → Op E) (i₀ : ι) (h : ℝ)
    (K L : Module.End ℂ (Dom F i₀ E)) (v : E) : E :=
  let R := inclined T.z
  let U := Multi.raised F i₀ (P T.z.1) h (regular_one site) (regular_zero site)
    (regular_pulse site (T.k,false)) (regular_zero site)
  let Φ := probe (Multi.chart F i₀) R (S:=site) (x:=0) (by simp [site]) T.m v
  ((K*L-L*K) Φ).val R - (U Φ).val R

/-- The actual and frozen residuals agree even without normalization. -/
theorem residual_freeze (T : Accuracy.Test F) (ha : Acts F i₀ h P B T.k K L) (v : E) :
    residual T P i₀ h K L v = Accuracy.residual T (P T.z.1) i₀ h v := by
  have hg := Sample.Binary.inclined_good (f:=Multi.chart F i₀) T.hz
  have he := ha.freeze hg T.m v
  have h₀ : inclined T.z 0 = T.z.1 := by simp [inclined]
  dsimp only at he
  rw [h₀] at he
  dsimp only [residual, Accuracy.residual]
  rw [he]

theorem residual_eq (T : Accuracy.Test F) (ha : Acts F i₀ h P B T.k K L)
    (ht : ∑ i, P T.z.1 i = 1) (v : E) :
    residual T P i₀ h K L v =
      (h:ℂ)^2 • (Accuracy.action (P T.z.1) (Accuracy.raw T)) v := by
  rw [residual_freeze T ha, Accuracy.residual_eq ht]

theorem residual_norm (T : Accuracy.Test F) (ha : Acts F i₀ h P B T.k K L)
    (ht : ∑ i, P T.z.1 i = 1) (v : E) :
    ‖residual T P i₀ h K L v‖ =
      h^2 * ‖(Accuracy.action (P T.z.1) (Accuracy.raw T)) v‖ := by
  rw [residual_freeze T ha, Accuracy.residual_norm ht]

/-- A unit-vector residual budget is equivalent to the same coefficient
budget at the event, after the exact factor of ℏ² is removed. -/
theorem residual_le_iff (T : Accuracy.Test F) (ha : Acts F i₀ h P B T.k K L)
    (ht : ∑ i, P T.z.1 i = 1) (hh : h ≠ 0) {δ : ℝ} (hd : 0 ≤ δ) :
    (∀ v : E, ‖v‖ = 1 → ‖residual T P i₀ h K L v‖ ≤ h^2 * δ) ↔
      ‖Accuracy.action (P T.z.1) (Accuracy.raw T)‖ ≤ δ := by
  constructor
  · intro hu
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
    intro v hv
    have he := hu v hv
    rw [residual_norm T ha ht] at he
    exact (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hh)).mp he
  · intro hu v hv
    rw [residual_norm T ha ht]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
    exact ((Accuracy.action (P T.z.1) (Accuracy.raw T)).le_opNorm v).trans
      (by rwa [hv, mul_one])

theorem residual_zero_iff (T : Accuracy.Test F) (ha : Acts F i₀ h P B T.k K L)
    (ht : ∑ i, P T.z.1 i = 1) (hh : h ≠ 0) :
    (∀ v : E, residual T P i₀ h K L v = 0) ↔
      Accuracy.action (P T.z.1) (Accuracy.raw T) = 0 := by
  constructor
  · intro he
    apply ContinuousLinearMap.ext
    intro v
    have he' := he v
    rw [residual_eq T ha ht] at he'
    exact (smul_eq_zero.mp he').resolve_left (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh))
  · intro he v
    rw [residual_eq T ha ht, he, ContinuousLinearMap.zero_apply, smul_zero]

#print axioms residual_freeze
#print axioms residual_eq
#print axioms residual_norm
#print axioms residual_le_iff
#print axioms residual_zero_iff
end ADM.Slice.LocalWeight
