import HorizontalGaugeAngular

/-! # A single rigid ambiguity for the recovered coordinate system -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace Angular
open Matrix

section Real
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_le {f : E → E} (hf : Differentiable ℝ f)
    (hd : ∀ x v, ‖fderiv ℝ f x v‖ = ‖v‖) (x y : E) :
    ‖f x - f y‖ ≤ ‖x - y‖ := by
  have hb (z : E) : ‖fderiv ℝ f z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [hd,one_mul]
  simpa only [one_mul] using (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z _ => hb z) (Set.mem_univ y) (Set.mem_univ x)

/-- For a diffeomorphism preserving tangent lengths, differentiate the
two-point distance identity to remove any position-dependent rotation. -/
theorem rigid (f : E ≃ E) (hf : Differentiable ℝ f) (hg : Differentiable ℝ f.symm)
    (hd : ∀ x v, ‖fderiv ℝ f x v‖ = ‖v‖) :
    ∃ S : E ≃ₗᵢ[ℝ] E, ∀ x, f x = S x + f 0 := by
  have hi (x v : E) : fderiv ℝ f (f.symm x) (fderiv ℝ f.symm x v) = v := by
    have he : f ∘ f.symm = id := funext f.apply_symm_apply
    rw [← ContinuousLinearMap.comp_apply,← fderiv_comp x (hf _) (hg _),he,fderiv_id]
    rfl
  have hh (x v : E) : ‖fderiv ℝ f.symm x v‖ = ‖v‖ :=
    (hd _ _).symm.trans (congrArg norm (hi x v))
  have dist (x y : E) : ‖f x - f y‖ = ‖x - y‖ :=
    le_antisymm (norm_le hf hd _ _) (by simpa using norm_le hg hh (f x) (f y))
  let S : E →ₗᵢ[ℝ] E := ⟨(fderiv ℝ f 0).toLinearMap,hd 0⟩
  have hS (x : E) : f x - f 0 = S x := by
    have ht : HasDerivAt (fun r : ℝ => r • x) x 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
    have he : HasDerivAt (fun r : ℝ => f (r • x)) (S x) 0 := by
      simpa only [zero_smul,Function.comp_def,S,LinearIsometry.coe_mk,
        ContinuousLinearMap.coe_coe] using (hf ((0:ℝ) • x)).hasFDerivAt.comp_hasDerivAt 0 ht
    have hd₁ := (he.sub_const (f x)).norm_sq
    have hd₂ := (ht.sub_const x).norm_sq
    simp only [zero_smul,dist] at hd₁
    have eq := hd₁.unique hd₂
    rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,dist,sub_zero,
      S.norm_map]
    rw [zero_smul,zero_sub,inner_neg_left,real_inner_self_eq_norm_sq,← neg_sub (f x) (f 0),
      inner_neg_left] at eq
    linarith only [eq]
  have hs : Function.Surjective S := by
    intro x
    refine ⟨f.symm (x + f 0),?_⟩
    rw [← hS,f.apply_symm_apply,add_sub_cancel_right]
  exact ⟨LinearIsometryEquiv.ofSurjective S hs,fun x => sub_eq_iff_eq_add.mp (hS x)⟩

end Real

abbrev Space := EuclideanSpace ℝ Axis
abbrev coord : Space ≃L[ℝ] V := EuclideanSpace.equiv Axis ℝ

def table (L : Space →L[ℝ] Space) : Table :=
  LinearMap.toMatrix' (coord.toLinearMap.comp (L.toLinearMap.comp coord.symm.toLinearMap))

theorem table_mul (L : Space →L[ℝ] Space) (v : V) :
    table L *ᵥ v = coord (L (coord.symm v)) := by
  rw [← Matrix.toLin'_apply,table]
  simp

theorem table_id {L M : Space →L[ℝ] Space} (h : ∀ x, L (M x) = x) :
    table L * table M = 1 := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,← mulVec_mulVec,table_mul,table_mul,
    coord.symm_apply_apply,h,coord.apply_symm_apply,one_mulVec]

theorem table_norm (v : Space) : ‖v‖^2 = coord v ⬝ᵥ coord v := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct,coord,Real.norm_eq_abs,pow_two]

variable {C : V → ℝ}

theorem norm_of_preserve (h : Cubic C) {L M : Space →L[ℝ] Space}
    (hi : ∀ v, L (M v) = v) (hs : ∀ v, M (L v) = v)
    (he : ∀ v, C (coord (L v)) = C (coord v)) (v : Space) : ‖L v‖ = ‖v‖ := by
  have ht : (table L)ᵀ = table M := by
    apply orthogonal h _ _ (table_id hi)
    intro v
    rw [table_mul,he,coord.apply_symm_apply]
  have he₁ : ‖L v‖^2 = ‖v‖^2 := by
    have hv : coord (L v) = table L *ᵥ coord v := by rw [table_mul,coord.symm_apply_apply]
    rw [table_norm,table_norm,hv,dotProduct_mulVec,← mulVec_transpose,ht,
      mulVec_mulVec,table_id hs,one_mulVec]
  nlinarith [norm_nonneg (L v),norm_nonneg v]

private theorem inverse_deriv (f : Space ≃ Space)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ f.symm) (x v : Space) :
    fderiv ℝ f (f.symm x) (fderiv ℝ f.symm x v) = v := by
  have hi : f ∘ f.symm = id := funext f.apply_symm_apply
  rw [← ContinuousLinearMap.comp_apply,← fderiv_comp x (hf _) (hg _),hi,fderiv_id]
  rfl

/-- Any two smooth lifts compatible with the directional data coincide
up to one rigid motion. Equality on a dense set of positions and
directions extends by continuity before applying this result. -/
theorem recover (h : Cubic C) (f g : Space ≃ Space)
    (hf : Differentiable ℝ f) (hfi : Differentiable ℝ f.symm)
    (hg : Differentiable ℝ g) (hgi : Differentiable ℝ g.symm)
    (he : ∀ x v, C (coord (fderiv ℝ f x v)) = C (coord (fderiv ℝ g x v))) :
    ∃ (S : Space ≃ₗᵢ[ℝ] Space) (p : Space), ∀ x, g x = S (f x) + p := by
  let R := f.symm.trans g
  have hr : Differentiable ℝ R := hg.comp hfi
  have hri : Differentiable ℝ R.symm := hf.comp hgi
  have hd (x v : Space) : ‖fderiv ℝ R x v‖ = ‖v‖ := by
    refine norm_of_preserve h (M:=fderiv ℝ R.symm (R x)) ?_ ?_ ?_ v
    · simpa using inverse_deriv R hr hri (R x)
    · exact inverse_deriv R.symm hri hr x
    intro w
    change C (coord (fderiv ℝ (g ∘ f.symm) x w)) = _
    rw [fderiv_comp x (hg _) (hfi _),ContinuousLinearMap.comp_apply,← he,
      inverse_deriv f hf hfi]
  obtain ⟨S,hS⟩ := rigid R hr hri hd
  refine ⟨S,R 0,fun x => ?_⟩
  simpa [R] using hS (f x)

#print axioms recover
#print axioms rigid
#print axioms norm_of_preserve
end Angular
end ADM.MovingGauge.Horizontal
