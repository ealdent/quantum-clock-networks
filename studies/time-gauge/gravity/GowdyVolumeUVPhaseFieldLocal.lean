import GowdyVolumeUVZeno

/-! # A local unitary preserves fibrewise linear dependence

Localized inner products give a common full-measure set for a fixed
pair of inputs. The scalar relating the two vectors may then be
chosen at each momentum.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVPhaseField
open History MeasureTheory Filter ArealWindow
open ArealFourier (tensor tensor_ae)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {Ω : E} {R : Product.Op (Kin E)}

theorem inner_ae (hloc : ∀ x : Kin E, ∀ᵐ k : ℝ, x k = 0 → R x k = 0)
    (x y : Kin E) :
    ∀ᵐ k : ℝ, ⟪R x k, R y k⟫_ℂ = ⟪x k, y k⟫_ℂ := by
  have hl : VolumeUVZeno.Locality (fun _ _ => R) := fun _ _ => hloc
  change (fun k => ⟪R x k, R y k⟫_ℂ) =ᵐ[volume] (fun k => ⟪x k, y k⟫_ℂ)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (L2.integrable_inner (𝕜 := ℂ) (R x) (R y)).integrableOn)
    (fun _ _ _ => (L2.integrable_inner (𝕜 := ℂ) x y).integrableOn) ?_
  intro S hS _
  have he : R (event hS y) = event hS (R y) := hl.event_comm 0 0 y hS
  rw [← event_coefficient hS, ← event_coefficient hS, ← he, LinearIsometryEquiv.inner_map_map]

theorem dependence_ae (hloc : ∀ x : Kin E, ∀ᵐ k : ℝ, x k = 0 → R x k = 0)
    (x y : Kin E) :
    ∀ᵐ k : ℝ, ∀ z : ℂ, x k = z • y k → R x k = z • R y k := by
  have hl : VolumeUVZeno.Locality (fun _ _ => R) := fun _ _ => hloc
  filter_upwards [inner_ae hloc x y, hl.norm_ae 0 0 x, hl.norm_ae 0 0 y] with k hi hx hy
  intro z hz
  have he : ‖R x k - z • R y k‖^2 = ‖x k - z • y k‖^2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul,
      inner_smul_right, inner_smul_right, hi, hx, hy]
  rw [hz, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0), sq_eq_zero_iff,
    norm_eq_zero, sub_eq_zero] at he
  exact he

#print axioms inner_ae
#print axioms dependence_ae

end ADM.Gowdy.VolumeUVPhaseField
