import DustMultiply

/-!
# Sign and absence of normalizable eigenstates

The sign is a consequence of the selected total energy band.
No statement about a pointwise dust density is made.
-/
noncomputable section
namespace DustEnergy.Band
open MeasureTheory Filter Set
open scoped InnerProductSpace

variable (B : Band)

private theorem norm_integral (f : B.Space) :
    ‖f‖ ^ 2 = ∫ x, RCLike.re ⟪f x, f x⟫_ℂ ∂B.μ := by
  rw [integral_re (L2.integrable_inner f f), ← L2.inner_def, inner_self_eq_norm_sq]

theorem energy_bounds (f : B.Space) :
    B.lo * ‖f‖ ^ 2 ≤ (⟪f, B.energy f⟫_ℂ).re ∧
    (⟪f, B.energy f⟫_ℂ).re ≤ B.hi * ‖f‖ ^ 2 := by
  let w (x : B.Point) := RCLike.re ⟪f x, f x⟫_ℂ
  let h (x : B.Point) := RCLike.re ⟪f x, B.energy f x⟫_ℂ
  have iw : Integrable w B.μ := (L2.integrable_inner (𝕜 := ℂ) f f).re
  have ih : Integrable h B.μ := (L2.integrable_inner (𝕜 := ℂ) f (B.energy f)).re
  have hp : ∀ᵐ x ∂B.μ, B.lo * w x ≤ h x ∧ h x ≤ B.hi * w x := by
    filter_upwards [B.energy_ae f] with x hx
    have he : h x = (x : ℝ) * w x := by
      unfold h w
      rw [hx, ← smul_eq_mul, inner_smul_right]
      exact Complex.re_ofReal_mul _ _
    have hw : 0 ≤ w x := by
      unfold w
      rw [inner_self_eq_norm_sq]
      exact sq_nonneg _
    rw [he]
    exact ⟨mul_le_mul_of_nonneg_right x.property.1 hw,
      mul_le_mul_of_nonneg_right x.property.2 hw⟩
  have he : (⟪f, B.energy f⟫_ℂ).re = ∫ x, h x ∂B.μ := by
    unfold h
    rw [integral_re (L2.integrable_inner f (B.energy f)), ← L2.inner_def]
    rfl
  rw [he, B.norm_integral, ← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono_ae (iw.const_mul _) ih (hp.mono fun _ x => x.1),
    integral_mono_ae ih (iw.const_mul _) (hp.mono fun _ x => x.2)⟩

theorem energy_negative (f : B.Space) (hf : f ≠ 0) : (⟪f, B.energy f⟫_ℂ).re < 0 :=
  (B.energy_bounds f).2.trans_lt
    (mul_neg_of_neg_of_pos B.negative (sq_pos_of_pos (norm_pos_iff.mpr hf)))

/-- Any multiplier whose specified level is null has no corresponding
    nonzero eigenvector. -/
theorem null_level {A : B.Space →L[ℂ] B.Space} {f : B.Space} {a : B.Point → ℂ} {c : ℂ}
    (mult : ⇑(A f) =ᵐ[B.μ] fun x => a x * f x)
    (null : ∀ᵐ x ∂B.μ, a x ≠ c)
    (eq : A f = c • f) : f = 0 := by
  apply Lp.ext
  filter_upwards [mult, Lp.coeFn_smul c f, null, Lp.coeFn_zero ℂ 2 B.μ] with x h i j k
  rw [eq, i, Pi.smul_apply, smul_eq_mul] at h
  rw [k]
  exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm j)

theorem no_eigenvector (f : B.Space) (hf : f ≠ 0) (c : ℂ) : B.energy f ≠ c • f := by
  intro h
  have thin : ∀ᵐ x ∂B.μ, B.coordinate x ≠ c := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using
      ((countable_singleton c).preimage B.coordinate_injective).measure_zero B.μ
  exact hf (B.null_level (B.energy_ae f) thin h)

#print axioms energy_bounds
#print axioms energy_negative
#print axioms null_level
#print axioms no_eigenvector
end DustEnergy.Band
