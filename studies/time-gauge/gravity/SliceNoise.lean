import SliceNoiseState
import SliceCountable

/-! # Compression cost outside the countable set of exceptional fit times -/
noncomputable section
namespace ADM.Slice
open scoped InnerProduct
open ContinuousLinearMap
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : E →ₗᵢ[ℂ] F)
open scoped InnerProductSpace

/-- Quantitative consequences of realizing a reading and a rate by
compressing two commuting, bounded, self-adjoint observables. -/
structure NoiseBounds (A B : Pair.Op F) : Prop where
  commutator :
    ‖compress J A * compress J B - compress J B * compress J A‖ ≤
      2 * ‖leak J A‖ * ‖leak J B‖
  square :
    ‖compress J A * compress J B - compress J B * compress J A‖^2 ≤
      4 * ‖intrinsic J A‖ * ‖intrinsic J B‖
  error : ∀ X W : Pair.Op E,
    ‖X * W - W * X‖ ≤ 2 * ‖leak J A‖ * ‖leak J B‖ +
      2 * ‖X - compress J A‖ * ‖W‖ + 2 * ‖compress J A‖ * ‖W - compress J B‖
  state : ∀ x : E,
    ‖⟪x,(compress J A * compress J B - compress J B * compress J A) x⟫_ℂ‖^2 ≤
      4 * (⟪x,intrinsic J A x⟫_ℂ).re * (⟪x,intrinsic J B x⟫_ℂ).re

theorem noise_bounds {A B : Pair.Op F} (ha : IsSelfAdjoint A) (hb : IsSelfAdjoint B)
    (hc : Commute A B) : NoiseBounds J A B :=
  ⟨compress_commutator J ha hb hc,compress_commutator_sq J ha hb hc,
    compress_error J ha hb hc,compress_state_sq J ha hb hc⟩

universe u

/-- The countable exceptional set is independent of the smaller Hilbert
space, the isometric embedding and the two target observables. The
derivative uses a fixed embedding, held constant while taking the limit. -/
theorem Fits.countable_noise (G : Pair.Field F) (g : ℝ → X → Pair.Block F)
    (Y v : ℝ → Pair.Op F) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ t ∉ bad,
      Fits G g t (Y t) → HasDerivAt Y (v t) t →
      IsSelfAdjoint (Y t) → IsSelfAdjoint (v t) →
      ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (L : H →ₗᵢ[ℂ] F),
        HasDerivAt (fun s => compress L (Y s)) (compress L (v t)) t ∧
        NoiseBounds L (Y t) (v t) := by
  refine ⟨_,Fits.countable G g Y v,?_⟩
  intro t ht hf hd hy hv H _ _ _ L
  have hc : Commute (Y t) (v t) := by
    by_contra h
    exact ht ⟨hf,hd,h⟩
  exact ⟨compress_deriv L hd,noise_bounds L hy hv hc⟩

#print axioms noise_bounds
#print axioms Fits.countable_noise
end ADM.Slice
