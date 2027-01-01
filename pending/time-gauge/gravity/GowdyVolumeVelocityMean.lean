import GowdyVolumeVelocityArea

/-! # Bounded velocity and integrable expectations -/
noncomputable section
namespace ADM.Gowdy.VolumeVelocity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
variable {X Y U V : Data G} {f g : ℝ →ᵇ ℂ}

theorem speed_eq (X : Data G) : speed G X = ((4/3:ℝ):ℂ) • top G X := by
  change (α : ℂ)⁻¹ • top G X = _
  rw [show (α:ℂ)⁻¹ = ((4/3:ℝ):ℂ) by norm_num [α]]

theorem speed_bound (X : Data G) : ‖speed G X‖ ≤ (4/3) * ‖X‖ := by
  rw [speed_eq,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4/3)]
  exact mul_le_mul_of_nonneg_left (top_le G X) (by norm_num)

theorem increment_bound (a b : ℝ) (x : Kin E) :
    ‖increment G a b x‖ ≤ 4/3 * |b-a| * ‖x‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 4/3 * ‖x‖) (fun t _ => ?_)).trans (le_of_eq (by ring))
  rw [observe,LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using speed_bound G (frame G t x)

theorem top_inner (X : Data G) : ⟪X,top G X⟫_ℂ = ⟪top G X,top G X⟫_ℂ := by
  have h : top G (top G X) = top G X := DFunLike.congr_fun (top_idem G) X
  rw [← ContinuousLinearMap.adjoint_inner_right (top G),top_adjoint,h]

theorem top_deficit (X : Data G) : ‖X - top G X‖^2 = ‖X‖^2 - ‖top G X‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),top_inner,inner_self_eq_norm_sq]
  ring

theorem speed_inner (X : Data G) :
    (⟪X,speed G X⟫_ℂ).re = 4/3 * ‖top G X‖^2 := by
  rw [speed_eq,inner_smul_right,top_inner,Complex.re_ofReal_mul,← RCLike.re_to_complex,inner_self_eq_norm_sq]

/-- The mean is used only when the stated moment exists. -/
def mean (x : Kin E) (t : ℝ) : ℝ :=
  ∫ u : ℝ, u * ‖chart G t x u‖^2

theorem mean_eq {x y : Kin E} {t : ℝ} (h : Area G t x y) :
    Integrable (fun u : ℝ => u * ‖chart G t x u‖^2) ∧
    mean G x t = (⟪x,y⟫_ℂ).re := by
  have hi := L2.integrable_inner (𝕜 := ℂ) (chart G t x) (chart G t y)
  have he : (fun u => (⟪chart G t x u,chart G t y u⟫_ℂ).re)
      =ᵐ[volume] fun u : ℝ => u * ‖chart G t x u‖^2 := by
    filter_upwards [h] with u hu
    rw [← hu,inner_smul_right,Complex.re_ofReal_mul,← RCLike.re_to_complex,inner_self_eq_norm_sq]
  refine ⟨hi.re.congr he,?_⟩
  rw [mean,← (chart G t).inner_map_map x y,L2.inner_def,← RCLike.re_to_complex,← integral_re hi]
  exact integral_congr_ae he.symm

#print axioms speed_eq
#print axioms speed_bound
#print axioms increment_bound
#print axioms top_inner
#print axioms top_deficit
#print axioms speed_inner
#print axioms mean_eq

end ADM.Gowdy.VolumeVelocity
