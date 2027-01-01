import GowdyVolumeUVProductLimit

/-! # Exact multiplication of complex tensor implementers

The class of admissible families is closed under composition. The finite
identities pass to strong limits without a residual scalar multiplier.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter
open Product (Vacuum Op Word Space Formal ket embed embed_dense embed_sum cutoff cutoff_ket
  cutoff_symm inverse ket_ext change_apply finite_site site Implements Restricted
  tendsto_of_ket cutoff_tendsto)
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem vacuum_inner (h : Vacuum H) : ⟪h.val,h.val⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h.property]
  simp

private theorem vacuum_error (h : Vacuum H) (U : Op H) :
    ‖h.val - U h.val‖ ^ 2 ≤ 2 * ‖⟪h.val,U h.val⟫_ℂ - 1‖ := by
  have hb := Complex.re_le_norm (1 - ⟪h.val,U h.val⟫_ℂ)
  rw [Complex.sub_re, Complex.one_re, norm_sub_rev] at hb
  rw [norm_sub_sq (𝕜 := ℂ), U.norm_map, h.property]
  change (1 : ℝ) ^ 2 - 2 * (⟪h.val,U h.val⟫_ℂ).re + 1 ^ 2 ≤ _
  linarith only [hb]

theorem comp_bound (h : Vacuum H) (U V : Op H) :
    ‖⟪h.val,V (U h.val)⟫_ℂ - 1‖ ≤
      2 * (‖⟪h.val,U h.val⟫_ℂ - 1‖ + ‖⟪h.val,V h.val⟫_ℂ - 1‖) := by
  have hv : ‖h.val - V.symm h.val‖ ^ 2 ≤ 2 * ‖⟪h.val,V h.val⟫_ℂ - 1‖ := by
    rw [← V.norm_map (h.val - V.symm h.val), map_sub, V.apply_symm_apply, norm_sub_rev]
    exact vacuum_error h V
  have hi : ⟪h.val,V (U h.val)⟫_ℂ - 1 =
      (⟪h.val,U h.val⟫_ℂ - 1) + (⟪h.val,V h.val⟫_ℂ - 1) +
        ⟪h.val - V.symm h.val,h.val - U h.val⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, vacuum_inner,
      V.symm.inner_map_eq_flip, V.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    ring
  rw [hi]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_inner_le_norm _ _)).trans ?_)
  nlinarith only [hv,vacuum_error h U,sq_nonneg (‖h.val - V.symm h.val‖ - ‖h.val - U h.val‖)]

theorem Admissible.trans {h : Vacuum H} {U V : ℕ → Op H}
    (hu : Admissible h U) (hv : Admissible h V) :
    Admissible h (fun i => (U i).trans (V i)) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => comp_bound h (U i) (V i))
    ((hu.add hv).mul_left 2)

theorem admissible_id (h : Vacuum H) :
    Admissible h (fun _ => LinearIsometryEquiv.refl ℂ H) := by
  simp [Admissible, vacuum_inner]
  exact summable_zero

theorem implement_comp (h : Vacuum H) (U V W : ℕ → Op H)
    (hu : Admissible h U) (hv : Admissible h V) (hw : Admissible h W)
    (hc : ∀ i y, V i (U i y) = W i y) (x : Space h) :
    implement h V hv (implement h U hu x) = implement h W hw x := by
  have he (n : ℕ) : (cutoff h U n).trans (cutoff h V n) = cutoff h W n := by
    apply ket_ext
    intro f
    simp only [LinearIsometryEquiv.trans_apply, cutoff_ket]
    apply congrArg ket
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Finset.range n <;> simp [change_apply,hi,hc]
  apply tendsto_nhds_unique (implement_move h V hv (implement_tendsto h U hu x))
  exact (implement_tendsto h W hw x).congr' (Eventually.of_forall fun n =>
    (DFunLike.congr_fun (he n) x).symm)

theorem implement_id (h : Vacuum H) (U : ℕ → Op H) (hu : Admissible h U)
    (hi : ∀ i y, U i y = y) (x : Space h) : implement h U hu x = x := by
  have he (n : ℕ) : cutoff h U n = LinearIsometryEquiv.refl ℂ (Space h) := by
    apply ket_ext
    intro f
    change cutoff h U n (ket f) = ket f
    rw [cutoff_ket]
    apply congrArg ket
    apply Subtype.ext
    funext i
    simp [change_apply,hi]
  have ht := implement_tendsto h U hu x
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem implement_trans (h : Vacuum H) (U V : ℕ → Op H)
    (hu : Admissible h U) (hv : Admissible h V) :
    (implement h U hu).trans (implement h V hv) =
      implement h (fun i => (U i).trans (V i)) (hu.trans hv) :=
  LinearIsometryEquiv.ext (implement_comp h U V _ hu hv (hu.trans hv) (fun _ _ => rfl))

theorem implement_refl (h : Vacuum H) :
    implement h (fun _ => LinearIsometryEquiv.refl ℂ H) (admissible_id h) =
      LinearIsometryEquiv.refl ℂ (Space h) :=
  LinearIsometryEquiv.ext (implement_id h _ (admissible_id h) (fun _ _ => rfl))

#print axioms comp_bound
#print axioms Admissible.trans
#print axioms admissible_id
#print axioms implement_comp
#print axioms implement_id
#print axioms implement_trans
#print axioms implement_refl

end ADM.Gowdy.VolumeUVProduct
