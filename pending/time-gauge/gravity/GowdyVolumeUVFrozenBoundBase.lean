import GowdyVolumeUVFrozenEst
import GowdyVolumeUVSiteBound
import GowdyVolumeUVFrozenUnit

/-! # Local overlap control for the occupied sites of a frozen word -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase)
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

private theorem spinor_C1 (g : ℝ) (z : Labels) :
    ContDiff ℝ 1 (fun t => (spinor g t z.val).1) ∧
    ContDiff ℝ 1 (fun t => (spinor g t z.val).2) := by
  have ht (r : ℝ) : ContDiff ℝ 1 (fun t : ℝ => phase (-r*t)) := by
    have hh : ContDiff ℝ 1 (fun t : ℝ => ((-r*t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    unfold phase
    fun_prop
  have hs := ht (slow g)
  have hf := ht (slow g+gap g)
  simp only [spinor]
  exact ⟨(hs.mul contDiff_const).sub (hf.mul contDiff_const),
    (hf.mul contDiff_const).sub (hs.mul contDiff_const)⟩

theorem fixedSite_lip (g L U : ℝ) (z : Labels) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc L U, ∀ u ∈ Icc L U,
      ‖fixedSite g t (ray z) - fixedSite g u (ray z)‖ ≤ C * |t-u| := by
  obtain ⟨hu,hv⟩ := spinor_C1 g z
  simp only [fixedSite_ray]
  exact squeezed_lip hu hv (fun t => spinor_det g t z) L U

private theorem unit_overlap {x y : Oscillator} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {C r : ℝ} (hC : 0 ≤ C) (hd : ‖y - x‖ ≤ C * |r|) :
    ‖⟪x,y⟫_ℂ - 1‖ ≤ (C + C^2) * |r| ∧
    1 - (⟪x,y⟫_ℂ).re ≤ (C + C^2) * |r|^2 := by
  constructor
  · have hxx : ⟪x,x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,hx]; norm_num
    rw [← hxx,← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hx,one_mul]
    exact hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg C))
      (abs_nonneg _))
  · have he := norm_sub_sq (𝕜 := ℂ) x y
    rw [hx,hy,norm_sub_rev] at he
    change ‖y-x‖^2 = 1^2 - 2 * (⟪x,y⟫_ℂ).re + 1^2 at he
    have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [mul_pow] at hs
    linarith only [he,hs,sq_nonneg ‖y-x‖,mul_nonneg hC (sq_nonneg |r|)]


theorem fixedSite_over (g L U : ℝ) (z : Labels) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc L U, ∀ u ∈ Icc L U,
      let q := ⟪fixedSite g u (ray z),fixedSite g t (ray z)⟫_ℂ
      ‖q-1‖ ≤ D * |t-u| ∧ 1-q.re ≤ D * |t-u|^2 := by
  obtain ⟨D,hD,he⟩ := fixedSite_lip g L U z
  refine ⟨D+D^2,by positivity,fun t ht u hu => ?_⟩
  exact unit_overlap (by rw [LinearIsometryEquiv.norm_map,ray_norm])
    (by rw [LinearIsometryEquiv.norm_map,ray_norm]) hD (he t ht u hu)

#print axioms fixedSite_lip
#print axioms fixedSite_over

end ADM.Gowdy.VolumeUV.Frozen
