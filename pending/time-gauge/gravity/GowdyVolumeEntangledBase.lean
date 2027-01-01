import GowdyVolumeChannelProduct

/-! # Two-branch norm estimates

An orthonormal pair satisfies a two-coefficient Bessel bound.
For a nonorthogonal unit pair, the excess in a sum of squares is
controlled by the absolute inner product.
-/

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
variable {v w : E}

theorem orthogonal_sq (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫_ℂ = 0)
    (α β : ℂ) : ‖α • v + β • w‖^2 = ‖α‖^2 + ‖β‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, hvw,
    norm_smul, norm_smul, hv, hw]
  simp

theorem bessel (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫_ℂ = 0)
    (z : E) : ‖⟪v,z⟫_ℂ‖^2 + ‖⟪w,z⟫_ℂ‖^2 ≤ ‖z‖^2 := by
  have he (x : E) : RCLike.re ⟪z,⟪x,z⟫_ℂ • x⟫_ℂ = ‖⟪x,z⟫_ℂ‖^2 := by
    rw [inner_smul_right, ← inner_conj_symm z x, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    rfl
  have hn := sq_nonneg ‖z - (⟪v,z⟫_ℂ • v + ⟪w,z⟫_ℂ • w)‖
  rw [norm_sub_sq (𝕜 := ℂ), orthogonal_sq hv hw hvw, inner_add_right,
    map_add, he, he] at hn
  linarith only [hn]

theorem overlap_sq (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (α β : ℂ) :
    ‖α • v + β • w‖^2 ≤ (‖α‖^2 + ‖β‖^2) * (1 + ‖⟪v,w⟫_ℂ‖) := by
  have he := RCLike.re_le_norm ⟪α • v, β • w⟫_ℂ
  rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj] at he
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
    norm_smul, norm_smul, hv, hw, mul_one, mul_one]
  linarith only [he, mul_nonneg (sq_nonneg (‖α‖ - ‖β‖)) (norm_nonneg ⟪v,w⟫_ℂ)]

private theorem coeff_sq (α β p q : ℂ) :
    ‖α * conj p‖^2 + ‖β * conj q‖^2 ≤
      (max ‖α‖ ‖β‖)^2 * (‖p‖^2 + ‖q‖^2) := by
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, mul_pow, mul_pow, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (sq_nonneg _))

private theorem twice_le {u K r : ℝ} (hK : 0 ≤ K) (hu : u^2 ≤ K * r^2) :
    2 * u ≤ K + r^2 := by
  refine le_of_sq_le_sq ?_ (add_nonneg hK (sq_nonneg _))
  linarith only [hu, sq_nonneg (K - r^2)]

/-- Uniform over arbitrary product vectors, including nonunit vectors. -/
theorem product_overlap {f g : Weyl.H} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (hfg : ⟪f,g⟫_ℂ = 0) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (α β : ℂ)
    {Y : Kin E} (hY : Product Y) :
    2 * RCLike.re ⟪α • tensor f v + β • tensor g w, Y⟫_ℂ ≤
      (max ‖α‖ ‖β‖)^2 * (1 + ‖⟪v,w⟫_ℂ‖) + ‖Y‖^2 := by
  obtain ⟨h,y,rfl⟩ := hY
  let z := (α * conj ⟪f,h⟫_ℂ) • v + (β * conj ⟪g,h⟫_ℂ) • w
  have he : ⟪α • tensor f v + β • tensor g w, tensor h y⟫_ℂ = ⟪z,y⟫_ℂ := by
    simp only [z, inner_add_left, inner_smul_left, tensor_inner, map_mul,
      starRingEnd_self_apply, mul_assoc]
  have hz : ‖z‖^2 ≤ (max ‖α‖ ‖β‖)^2 * (1 + ‖⟪v,w⟫_ℂ‖) * ‖h‖^2 := by
    refine (overlap_sq hv hw _ _).trans ?_
    rw [mul_right_comm ((max ‖α‖ ‖β‖)^2)]
    exact mul_le_mul_of_nonneg_right
      ((coeff_sq α β _ _).trans (mul_le_mul_of_nonneg_left (bessel hf hg hfg h) (sq_nonneg _)))
      (by positivity)
  rw [he, tensor_norm]
  refine (mul_le_mul_of_nonneg_left (RCLike.re_le_norm _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply twice_le (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm z y) 2).trans ?_
  rw [mul_pow, mul_pow ‖h‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)

#print axioms orthogonal_sq
#print axioms bessel
#print axioms overlap_sq
#print axioms product_overlap

end ADM.Gowdy.VolumeEntangled
