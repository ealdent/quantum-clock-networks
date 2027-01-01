import GowdySinglePOVM

/-! # Operator estimates for selecting a finite set of outcomes

An event in a finite instrument determines a positive contraction.
The squared error relative to the identity is bounded by the weight
of the rejected outcomes. No sharpness of the effects is assumed. -/

noncomputable section
namespace ADM.Gowdy.Single.Instrument
open scoped InnerProductSpace
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (B : Instrument A E)

/-- The effect corresponding to a finite set of accepted outcomes. -/
def selection (F : Finset A) : E →L[ℂ] E := ∑ i ∈ F, B.effect i

theorem selection_inner (F : Finset A) (x y : E) :
    ⟪B.selection F x, y⟫_ℂ = ∑ i ∈ F, ⟪B.branch i x, B.branch i y⟫_ℂ := by
  simp only [selection, ContinuousLinearMap.sum_apply, sum_inner, effect_inner]

theorem selection_symmetric (F : Finset A) (x y : E) :
    ⟪B.selection F x, y⟫_ℂ = ⟪x, B.selection F y⟫_ℂ := by
  simp only [selection, ContinuousLinearMap.sum_apply, sum_inner, inner_sum, effect_symmetric]

theorem selection_mass (F : Finset A) (x : E) :
    ⟪x, B.selection F x⟫_ℂ = (B.mass x F : ℂ) := B.effect_mass F x

omit [CompleteSpace E] in
theorem mass_le_norm_sq (F : Finset A) (x : E) : B.mass x F ≤ ‖x‖^2 := by
  rw [← B.unit x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

theorem selection_inner_sq_le (F : Finset A) (x y : E) :
    ‖⟪B.selection F x, y⟫_ℂ‖^2 ≤ B.mass x F * B.mass y F := by
  rw [selection_inner]
  have hs := (norm_sum_le F (fun i => ⟪B.branch i x, B.branch i y⟫_ℂ)).trans
    (Finset.sum_le_sum (fun _ _ => norm_inner_le_norm _ _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hs 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq F (fun i => ‖B.branch i x‖) (fun i => ‖B.branch i y‖))

theorem selection_sq_le (F : Finset A) (x : E) :
    ‖B.selection F x‖^2 ≤ B.mass x F := by
  have hm : 0 ≤ B.mass x F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases he : B.selection F x = 0
  · simpa only [he, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using hm
  have h := (B.selection_inner_sq_le F x (B.selection F x)).trans
    (mul_le_mul_of_nonneg_left (B.mass_le_norm_sq F _) hm)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq (‖B.selection F x‖^2)] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr he))

theorem selection_norm_le (F : Finset A) (x : E) : ‖B.selection F x‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((B.selection_sq_le F x).trans (B.mass_le_norm_sq F x))

theorem selection_compl [DecidableEq A] (F : Finset A) (x : E) :
    B.selection Fᶜ x = x - B.selection F x := by
  have h : B.selection F + B.selection Fᶜ = 1 :=
    (Finset.sum_add_sum_compl F B.effect).trans B.effect_sum
  exact eq_sub_of_add_eq' (congrArg (fun T : E →L[ℂ] E => T x) h)

theorem selection_sub_sq_le (F : Finset A) (x : E) :
    ‖B.selection F x - x‖^2 ≤ ‖x‖^2 - B.mass x F := by
  rw [norm_sub_sq (𝕜 := ℂ), B.selection_symmetric, B.selection_mass,
    RCLike.re_to_complex, Complex.ofReal_re]
  linarith only [B.selection_sq_le F x]

theorem selection_commute (F : Finset A) (T : E →L[ℂ] E)
    (h : ∀ i, Commute T (B.branch i))
    (hb : ∀ i, Commute T (ContinuousLinearMap.adjoint (B.branch i))) :
    Commute T (B.selection F) :=
  Commute.sum_right F B.effect T fun i _ => (hb i).mul_right (h i)

theorem selection_comm (F : Finset A) (T : E →L[ℂ] E)
    (h : ∀ i x, T (B.branch i x) = B.branch i (T x))
    (hb : ∀ i x, T (ContinuousLinearMap.adjoint (B.branch i) x) =
      ContinuousLinearMap.adjoint (B.branch i) (T x)) (x : E) :
    T (B.selection F x) = B.selection F (T x) := by
  simp only [selection, ContinuousLinearMap.sum_apply, map_sum, effect,
    ContinuousLinearMap.mul_apply, hb, h]

#print axioms selection
#print axioms selection_inner
#print axioms selection_symmetric
#print axioms selection_mass
#print axioms mass_le_norm_sq
#print axioms selection_inner_sq_le
#print axioms selection_sq_le
#print axioms selection_norm_le
#print axioms selection_compl
#print axioms selection_sub_sq_le
#print axioms selection_commute
#print axioms selection_comm

end ADM.Gowdy.Single.Instrument
