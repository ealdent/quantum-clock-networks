import GowdyVolumeMinBase

/-! # Minimizers and cyclic projection -/

noncomputable section
namespace ADM.Gowdy.VolumeMin
open VolumeProp VolumeGraph VolumeRotor VolumeSubtract
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

section Rayleigh

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (A : Model E) (t : ℝ)

theorem eigen_form {x : E} {r : ℝ} (he : A.C t x = (r : ℂ) • x) :
    (⟪x,A.C t x⟫_ℂ).re = r * ‖x‖^2 := by
  rw [he,inner_smul_right,Complex.re_ofReal_mul]
  exact congrArg (r * ·) (inner_self_eq_norm_sq (𝕜 := ℂ) x)

theorem minimizing_eigen {x : E} (hx : x ≠ 0)
    (he : (⟪x,A.C t x⟫_ℂ).re ≤ ground A t * ‖x‖^2) :
    A.C t x = (ground A t : ℂ) • x := by
  have hm : IsMinOn (A.C t).reApplyInnerSelf (Metric.sphere 0 ‖x‖) x := by
    intro y hy
    have h : ‖y‖ = ‖x‖ := by simpa using hy
    change (⟪A.C t x,x⟫_ℂ).re ≤ (⟪A.C t y,y⟫_ℂ).re
    rw [← inner_conj_symm (A.C t x) x,← inner_conj_symm (A.C t y) y,
      Complex.conj_re,Complex.conj_re]
    exact he.trans (by simpa only [h] using ground_lower A t y)
  exact ((A.C_sa t).hasEigenvector_of_isMinOn hx hm).apply_eq_smul

end Rayleigh

variable {N m : ℕ} [NeZero N] [NeZero m]

variable (A : Lattice N (Space N m)) (t : ℝ)

theorem fixed_ground_vector
    (hu : uniform (Config N m) ∈ fixed A)
    (hd : ∀ x, (⟪modulus x,C A t (modulus x)⟫_ℂ).re ≤ (⟪x,C A t x⟫_ℂ).re) :
    ∃ y : fixed A, y ≠ 0 ∧ (physical A).C t y = (ground (model A) t : ℂ) • y := by
  obtain ⟨x,hn,he⟩ := ground_vector (model A) t
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  have hy : modulus x ≠ 0 := norm_ne_zero_iff.mp (by rw [modulus_norm,hn]; norm_num)
  have hm : C A t (modulus x) = (ground (model A) t : ℂ) • modulus x :=
    minimizing_eigen (model A) t hy ((hd x).trans_eq
      (by rw [modulus_norm]; exact eigen_form _ _ he))
  refine ⟨⟨VolumeGraph.average A (modulus x),average_fixed A _⟩,
    fun h => average_ne_zero A hu hx (congrArg Subtype.val h),?_⟩
  apply Subtype.ext
  rw [physical_C]
  change C A t (VolumeGraph.average A (modulus x)) =
    (ground (model A) t : ℂ) • VolumeGraph.average A (modulus x)
  rw [← average_C,hm,← projection_eq,← projection_eq,map_smul]

theorem ground_eq_of_modulus
    (hu : uniform (Config N m) ∈ fixed A)
    (hd : ∀ x, (⟪modulus x,C A t (modulus x)⟫_ℂ).re ≤ (⟪x,C A t x⟫_ℂ).re) :
    ground (model A) t = ground (physical A) t := by
  obtain ⟨y,hy,he⟩ := fixed_ground_vector A t hu hd
  letI : Nontrivial (fixed A) := ⟨y,0,hy⟩
  apply le_antisymm
  · apply (le_ground (physical A) t _).mpr
    intro z
    change ground (model A) t * ‖z.val‖^2 ≤
      (⟪z.val,((physical A).C t z).val⟫_ℂ).re
    rw [physical_C]
    exact ground_lower (model A) t z.val
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hy))
  exact (ground_lower (physical A) t y).trans_eq (eigen_form _ _ he)

#print axioms eigen_form
#print axioms minimizing_eigen
#print axioms fixed_ground_vector
#print axioms ground_eq_of_modulus

end ADM.Gowdy.VolumeMin
