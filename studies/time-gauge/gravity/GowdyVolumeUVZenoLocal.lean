import GowdyVolumeUVZenoBase
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Local unitaries preserve fibre norms

Locality passes scalar momentum cuts through the unitary. Equality
of the two integrated norm squares on each measurable set then gives
pointwise equality almost everywhere.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVZeno
open History MeasureTheory Filter ArealWindow VolumeFlow
open ArealFourier (fourier tensor tensor_ae)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → ℝ → Product.Op (Kin E)} {Ω : E}
variable {d : ℝ → ℝ} {H : ℕ → ℝ} {L : ℝ → ℝ → ℂ} {K C : ℝ}
variable {m n : ℕ} {f : Weyl.H}

theorem Locality.event_comm (hloc : Locality U) (a b : ℝ) (x : Kin E)
    {S : Set ℝ} (hS : MeasurableSet S) :
    U a b (event hS x) = event hS (U a b x) := by
  apply Lp.ext
  filter_upwards [hloc a b (event hS x), hloc a b (x - event hS x), event_ae hS x,
    event_ae hS (U a b x), Lp.coeFn_sub x (event hS x),
    Lp.coeFn_sub (U a b x) (U a b (event hS x))] with k h₁ h₂ hx hy hs ht
  rw [hy]
  by_cases hk : k ∈ S
  · rw [Set.indicator_of_mem hk]
    have hz := h₂ (by rw [hs, Pi.sub_apply, hx, Set.indicator_of_mem hk, sub_self])
    rw [map_sub, ht, Pi.sub_apply, sub_eq_zero] at hz
    exact hz.symm
  rw [Set.indicator_of_notMem hk]
  exact h₁ (by rw [hx, Set.indicator_of_notMem hk])

theorem Locality.norm_ae (hloc : Locality U) (a b : ℝ) (x : Kin E) :
    ∀ᵐ k : ℝ, ‖U a b x k‖ = ‖x k‖ := by
  have hi (y : Kin E) : Integrable (fun k : ℝ => ‖y k‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp y).1).mp (Lp.memLp y)
  have he : (fun k : ℝ => ‖U a b x k‖^2) =ᵐ[volume] (fun k : ℝ => ‖x k‖^2) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => (hi _).integrableOn) (fun _ _ _ => (hi _).integrableOn) ?_
    intro S hS _
    rw [← event_norm_sq hS, ← event_norm_sq hS, ← hloc.event_comm, LinearIsometryEquiv.norm_map]
  filter_upwards [he] with k hk
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hk

#print axioms Locality.event_comm
#print axioms Locality.norm_ae

end ADM.Gowdy.VolumeUVZeno
