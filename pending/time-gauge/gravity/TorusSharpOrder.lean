import TorusSharpOrderContract

/-! # Positivity and comparison on a dense span of invariant fibers -/
noncomputable section
namespace ADM.Quantum.Sharp
open Set
open scoped InnerProductSpace
set_option maxHeartbeats 540000

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private theorem shifted_contract (C : E →L[ℂ] E) (hC : IsSelfAdjoint C)
    (hb : ∀ y, ‖C y‖ ≤ ‖y‖) (x : E)
    (h : 0 ≤ (⟪x - C x,C (x - C x)⟫_ℂ).re) :
    ‖x - C x‖ ≤ ‖x‖ := by
  have hu : (⟪C x,C (C x)⟫_ℂ).re ≤ ‖C x‖^2 :=
    (re_inner_le_norm (𝕜 := ℂ) _ _).trans
      ((mul_le_mul_of_nonneg_left (hb (C x)) (norm_nonneg _)).trans_eq (sq _).symm)
  have he : ⟪C x,C x⟫_ℂ = ⟪x,C (C x)⟫_ℂ := hC.isSymmetric _ _
  have hn : (⟪C x,C x⟫_ℂ).re = ‖C x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,← he,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,hn] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖x‖^2 - 2 * (⟪x,C x⟫_ℂ).re + ‖C x‖^2 ≤ ‖x‖^2
  linarith only [h,hu,sq_nonneg ‖C x‖]

/-- Self-adjointness and invariance suffice to control all cross terms
between distinct, possibly overlapping, ranges. -/
theorem positive_of_invariant (V : ι → F →ₗᵢ[ℂ] E)
    (hd : Dense ((Submodule.span ℂ (⋃ i, Set.range (V i))) : Set E))
    (B : E →L[ℂ] E) (hB : IsSelfAdjoint B)
    (hi : ∀ i x, B (V i x) ∈ Set.range (V i))
    (h : ∀ i x, 0 ≤ (⟪V i x,B (V i x)⟫_ℂ).re) (x : E) :
    0 ≤ (⟪x,B x⟫_ℂ).re := by
  let r := (‖B‖+1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  let C := (r:ℂ) • B
  have hC : IsSelfAdjoint C :=
    IsSelfAdjoint.smul (show IsSelfAdjoint (r:ℂ) by simp [IsSelfAdjoint]) hB
  have hb (y : E) : ‖C y‖ ≤ ‖y‖ := by
    rw [show C y = (r:ℂ) • B y from rfl,norm_smul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hr]
    exact (inv_mul_le_iff₀ (by positivity : 0 < ‖B‖+1)).mpr
      ((B.le_opNorm y).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  have eq (y : E) : (⟪y,C y⟫_ℂ).re = r * (⟪y,B y⟫_ℂ).re := by
    rw [show C y = (r:ℂ) • B y from rfl,inner_smul_right]
    simp [Complex.mul_re]
  have inv (i : ι) (y : F) : (1-C) (V i y) ∈ Set.range (V i) := by
    obtain ⟨z,hz⟩ := hi i y
    refine ⟨y - (r:ℂ) • z,?_⟩
    rw [map_sub,map_smul,hz]
    rfl
  have hc (i : ι) (y : F) : ‖(1-C) (V i y)‖ ≤ ‖V i y‖ := by
    apply shifted_contract C hC hb (V i y)
    obtain ⟨z,hz⟩ := inv i y
    change V i z = V i y - C (V i y) at hz
    rw [← hz,eq]
    exact mul_nonneg hr.le (h i z)
  have hall := contract_of_fibers V hd (1-C) ((IsSelfAdjoint.one (E →L[ℂ] E)).sub hC) inv hc x
  change ‖x - C x‖ ≤ ‖x‖ at hall
  have hs := pow_le_pow_left₀ (norm_nonneg _) hall 2
  rw [norm_sub_sq (𝕜 := ℂ)] at hs
  change ‖x‖^2 - 2 * (⟪x,C x⟫_ℂ).re + ‖C x‖^2 ≤ ‖x‖^2 at hs
  apply nonneg_of_mul_nonneg_right (a := r) _ hr
  rw [← eq]
  linarith only [hs,sq_nonneg ‖C x‖]

/-- Positivity on intertwining fibers is global. No completeness or
self-adjointness hypotheses on the restriction space are required. -/
theorem positive_of_fibers (V : ι → F →ₗᵢ[ℂ] E)
    (hd : Dense ((Submodule.span ℂ (⋃ i, Set.range (V i))) : Set E))
    (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (D : ι → F →L[ℂ] F)
    (hi : ∀ i x, B (V i x) = V i (D i x))
    (h : ∀ i x, 0 ≤ (⟪x,D i x⟫_ℂ).re) (x : E) :
    0 ≤ (⟪x,B x⟫_ℂ).re := by
  refine positive_of_invariant V hd B hB (fun i y => ⟨D i y,(hi i y).symm⟩) ?_ x
  intro i y
  rw [hi,(V i).inner_map_map]
  exact h i y

private theorem square_form (T : E →L[ℂ] E) (hT : IsSelfAdjoint T) (x : E) :
    (⟪x,(T^2) x⟫_ℂ).re = ‖T x‖^2 := by
  have ht : ⟪T x,T x⟫_ℂ = ⟪x,T (T x)⟫_ℂ := hT.isSymmetric _ _
  rw [sq,ContinuousLinearMap.mul_apply,← ht]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The comparison passes to arbitrary superpositions across fibers.
Neither commutation of the two operators nor disjointness is assumed. -/
theorem quadratic_of_fibers (V : ι → F →ₗᵢ[ℂ] E)
    (hd : Dense ((Submodule.span ℂ (⋃ i, Set.range (V i))) : Set E))
    (S T : E →L[ℂ] E) (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (s t : ι → F →L[ℂ] F)
    (hs : ∀ i x, S (V i x) = V i (s i x))
    (ht : ∀ i x, T (V i x) = V i (t i x))
    (h : ∀ i x, ‖s i x‖^2 ≤ 2 * (‖t i x‖^2 + ‖x‖^2)) (x : E) :
    ‖S x‖^2 ≤ 2 * (‖T x‖^2 + ‖x‖^2) := by
  let B := (T^2 + 1) + (T^2 + 1) - S^2
  have h₁ := (hT.pow 2).add (IsSelfAdjoint.one (E →L[ℂ] E))
  have hB : IsSelfAdjoint B := (h₁.add h₁).sub (hS.pow 2)
  have he (y : E) : (⟪y,B y⟫_ℂ).re = 2*(‖T y‖^2 + ‖y‖^2) - ‖S y‖^2 := by
    have hy : (⟪y,y⟫_ℂ).re = ‖y‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    simp only [B,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,inner_sub_right,inner_add_right,Complex.sub_re,
      Complex.add_re,hy,square_form T hT,square_form S hS,two_mul]
  rw [← sub_nonneg,← he]
  refine positive_of_invariant V hd B hB ?_ ?_ x
  · intro i y
    refine ⟨(t i (t i y) + y) + (t i (t i y) + y) - s i (s i y),?_⟩
    simp only [B,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.one_apply,sq,ContinuousLinearMap.mul_apply,hs,ht,map_sub,map_add]
  · intro i y
    rw [he,hs,ht,LinearIsometry.norm_map,LinearIsometry.norm_map,LinearIsometry.norm_map]
    exact sub_nonneg.mpr (h i y)

#print axioms positive_of_invariant
#print axioms positive_of_fibers
#print axioms quadratic_of_fibers

end ADM.Quantum.Sharp
