import GowdyVolumeMultNorm

/-! # Algebra of the volume weights and the orthogonal first projection -/
noncomputable section
namespace ADM.Gowdy.VolumeMult
open History MeasureTheory Set Filter VolumeProp VolumeChart VolumeUnitary
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)

private theorem ae_ext {L R : Data G →L[ℂ] Data G}
    (h : ∀ Y : Data G, ⇑(L Y).val =ᵐ[volume] ⇑(R Y).val) : L = R := by
  apply ContinuousLinearMap.ext
  intro Y
  exact Subtype.ext (Lp.ext (h Y))

theorem weight_one : weight G 1 = 1 := by
  apply ae_ext G
  intro Y
  change ⇑(weight G 1 Y).val =ᵐ[volume] ⇑Y.val
  filter_upwards [weight_ae G 1 Y] with b hb
  rw [hb]
  exact one_smul ℂ _

theorem weight_mul (f g : ℝ →ᵇ ℂ) : weight G (f*g) = weight G f * weight G g := by
  apply ae_ext G
  intro Y
  rw [ContinuousLinearMap.mul_apply]
  filter_upwards [weight_ae G (f*g) Y,weight_ae G f (weight G g Y),weight_ae G g Y]
    with b h₁ h₂ h₃
  rw [h₁,h₂,h₃,BoundedContinuousFunction.mul_apply,mul_smul]

theorem weight_comm (f g : ℝ →ᵇ ℂ) : weight G f * weight G g = weight G g * weight G f := by
  rw [← weight_mul,← weight_mul,mul_comm f g]

theorem top_weight (f : ℝ →ᵇ ℂ) : top G * weight G f = weight G f * top G := by
  apply ae_ext G
  intro Y
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  filter_upwards [top_ae G (weight G f Y),weight_ae G f Y,weight_ae G f (top G Y),top_ae G Y]
    with b h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  change WithLp.toLp 2 (f b • (Y.val b).ofLp.1,(0:F)) =
    WithLp.toLp 2 (f b • (Y.val b).ofLp.1,f b • (0:F))
  rw [smul_zero]

theorem top_idem : top G * top G = top G := by
  apply ae_ext G
  intro Y
  rw [ContinuousLinearMap.mul_apply]
  filter_upwards [top_ae G (top G Y),top_ae G Y] with b h₁ h₂
  rw [h₁,h₂]
  rfl

theorem weight_add (f g : ℝ →ᵇ ℂ) : weight G (f+g) = weight G f + weight G g := by
  apply ae_ext G
  intro Y
  change ⇑(weight G (f+g) Y).val =ᵐ[volume] ⇑((weight G f Y).val+(weight G g Y).val)
  filter_upwards [weight_ae G (f+g) Y,weight_ae G f Y,weight_ae G g Y,
    Lp.coeFn_add (weight G f Y).val (weight G g Y).val] with b h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.add_apply,h₂,h₃,BoundedContinuousFunction.add_apply,add_smul]

theorem weight_smul (c : ℂ) (f : ℝ →ᵇ ℂ) : weight G (c • f) = c • weight G f := by
  apply ae_ext G
  intro Y
  change ⇑(weight G (c • f) Y).val =ᵐ[volume] ⇑(c • (weight G f Y).val)
  filter_upwards [weight_ae G (c • f) Y,weight_ae G f Y,Lp.coeFn_smul c (weight G f Y).val]
    with b h₁ h₂ h₃
  rw [h₁,h₃,Pi.smul_apply,h₂,BoundedContinuousFunction.smul_apply,smul_eq_mul,mul_smul]

#print axioms weight_one
#print axioms weight_mul
#print axioms weight_comm
#print axioms top_weight
#print axioms top_idem
#print axioms weight_add
#print axioms weight_smul

end ADM.Gowdy.VolumeMult
