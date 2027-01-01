import SliceOrthogonalBandsPower

/-! # Bounded operators commuting with the position meter cannot mix separated bands

The argument uses polynomial powers of a shifted meter. In particular no
smooth cutoffs, self-adjointness of A, or spectral multiplicity hypotheses
are required.
-/
noncomputable section
namespace ADM.Slice.Shift
open Pair Set Filter MeasureTheory
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 950000

variable {f : ℝ → ℝ} {hf : Continuous f} {hb : ∃ C : ℝ, ∀ r, |f r| ≤ C}
    {A : Op H} {a b c : ℝ} {ξ ζ : H}

/-- Restriction of A ζ to the lower band vanishes. -/
theorem high_no_leak (hc : Commute A (meter f hf hb)) (hab : a < b)
    (hζ : ∀ᵐ y ∂volume, ζ y ≠ 0 → b ≤ f y) :
    ∀ᵐ x ∂volume, f x ≤ a → (A ζ) x = 0 := by
  let c := max hb.choose b + 1
  have hcf (x : ℝ) : f x ≤ c := by
    dsimp [c]
    linarith [le_max_left hb.choose b, le_abs_self (f x),hb.choose_spec x]
  have hcb : b < c := by
    dsimp [c]
    linarith [le_max_right hb.choose b]
  have hca := hab.trans hcb
  let S := {x | f x ≤ a}
  have hs : MeasurableSet S := measurableSet_le hf.measurable measurable_const
  have hi := (Lp.memLp (A ζ)).indicator hs
  let η : H := hi.toLp _
  have hη : ⇑η =ᵐ[volume] S.indicator (⇑(A ζ)) := hi.coeFn_toLp
  have hn (n : ℕ) : (c-a)^n * ‖η‖ ≤ (c-b)^n * (‖A‖ * ‖ζ‖) := by
    have he := low_power_bound hf hb hcf hca.le hη n
    rw [← ContinuousLinearMap.mul_apply,← ((reverse_commute hc c).pow_right n).eq,
      ContinuousLinearMap.mul_apply] at he
    refine (he.trans (A.le_opNorm _)).trans ?_
    exact (mul_le_mul_of_nonneg_left (high_power_bound hf hb hcf hζ n)
      (norm_nonneg A)).trans_eq (by ring)
  have hn' (n : ℕ) : ‖η‖ ≤ ((c-b)/(c-a))^n * (‖A‖*‖ζ‖) := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (sub_pos.mpr hca) n),mul_comm ‖η‖]
    exact hn n
  have hh : Tendsto (fun n : ℕ => ((c-b)/(c-a))^n * (‖A‖*‖ζ‖)) atTop (𝓝 0) := by
    have h₁ := sub_pos.mpr hca
    have h₂ := sub_pos.mpr hcb
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg h₂.le h₁.le) ((div_lt_one h₁).mpr (by linarith))).mul_const (‖A‖*‖ζ‖)
  have hzero : η = 0 :=
    norm_eq_zero.mp (le_antisymm (ge_of_tendsto hh (Eventually.of_forall hn')) (norm_nonneg _))
  rw [hzero] at hη
  filter_upwards [hη,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hz hx'
  rw [hz,indicator_of_mem (show x ∈ S from hx')] at hx
  exact hx.symm

/-- The closed upper band itself is invariant, by countably many lower cutoffs. -/
theorem preserves_high (hc : Commute A (meter f hf hb))
    (hζ : ∀ᵐ y ∂volume, ζ y ≠ 0 → b ≤ f y) :
    ∀ᵐ x ∂volume, (A ζ) x ≠ 0 → b ≤ f x := by
  have h (q : ℚ) : ∀ᵐ x ∂volume, (q:ℝ) < b → f x ≤ (q:ℝ) → (A ζ) x = 0 := by
    by_cases hq : (q:ℝ) < b
    · exact (high_no_leak hc hq hζ).mono fun _ hx _ => hx
    exact Eventually.of_forall fun _ hx => (hq hx).elim
  filter_upwards [ae_all_iff.mpr h] with x hx hne
  by_contra! hlt
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
  exact hne (hx q hq' hq.le)

/-- Test vectors can have arbitrary phases or norm, including zero. -/
theorem orthogonal_bands (hc : Commute A (meter f hf hb)) (hab : a < b)
    (hξ : ∀ᵐ y ∂volume, ξ y ≠ 0 → f y ≤ a)
    (hζ : ∀ᵐ y ∂volume, ζ y ≠ 0 → b ≤ f y) :
    ⟪ξ,A ζ⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hξ, high_no_leak hc hab hζ] with x hx hz
  by_cases h : ξ x = 0
  · simp only [h,inner_zero_left,Pi.zero_apply]
  simp only [hz (hx h),inner_zero_right,Pi.zero_apply]

/-- Both directions vanish even for a general bounded operator in the commutant. -/
theorem orthogonal_bands_rev (hc : Commute A (meter f hf hb)) (hab : a < b)
    (hξ : ∀ᵐ y ∂volume, ξ y ≠ 0 → f y ≤ a)
    (hζ : ∀ᵐ y ∂volume, ζ y ≠ 0 → b ≤ f y) :
    ⟪ζ,A ξ⟫_ℂ = 0 := by
  have had : Commute (ContinuousLinearMap.adjoint A) (meter f hf hb) := by
    have h := hc.star_star
    rw [(meter_selfAdjoint f hf hb).star_eq] at h
    exact h
  have h := orthogonal_bands had hab hξ hζ
  rw [ContinuousLinearMap.adjoint_inner_right] at h
  rw [← inner_conj_symm, h, map_zero]

#print axioms high_no_leak
#print axioms preserves_high
#print axioms orthogonal_bands
#print axioms orthogonal_bands_rev
end ADM.Slice.Shift
