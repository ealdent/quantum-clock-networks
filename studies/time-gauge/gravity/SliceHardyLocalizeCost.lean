import SliceHardyLocalizeBand

/-! # Energy required for discrimination and localization -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter Set MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {α δ : ℝ}

private theorem contraction_diff {A : Pair.Op Space} (hA : ‖A‖ ≤ 1)
    {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x,A x⟫_ℂ - ⟪y,A y⟫_ℂ‖ ≤ 2 * ‖x-y‖ := by
  rw [show ⟪x,A x⟫_ℂ - ⟪y,A y⟫_ℂ = ⟪x-y,A x⟫_ℂ + ⟪y,A (x-y)⟫_ℂ by
    rw [map_sub,inner_sub_left,inner_sub_right]; abel,two_mul]
  apply norm_add_le_of_le
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((A.unit_le_opNorm x hx.le).trans hA))
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hy,one_mul]
  exact (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)

/-- Arbitrary contractions, including effects on the positive-frequency sector.
The form only needs the first moment. -/
theorem discriminate_form {x : Space} (hn : ‖x‖ = 1)
    (hi : Integrable (fun r : ℝ => r * ‖fourier (embed x) r‖^2) volume)
    {A : Pair.Op Space} (hA : ‖A‖ ≤ 1) (s t : ℝ) :
    ‖⟪flow t x,A (flow t x)⟫_ℂ - ⟪flow s x,A (flow s x)⟫_ℂ‖^2 ≤
      8 * |t-s| * ∫ r : ℝ, r * ‖fourier (embed x) r‖^2 := by
  have hu (t : ℝ) : ‖flow t x‖ = 1 := by
    rw [← embed.norm_map,intertwine,LinearIsometryEquiv.norm_map,LinearIsometry.norm_map,hn]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (contraction_diff hA (hu t) (hu s)) 2
  linarith only [hh,flow_speed_moment x hi s t]

theorem discriminate (x : ↥(GroupLaw.domain flow)) (hn : ‖x.val‖ = 1)
    {A : Pair.Op Space} (hA : ‖A‖ ≤ 1) (s t : ℝ) :
    ‖⟪flow t x.val,A (flow t x.val)⟫_ℂ - ⟪flow s x.val,A (flow s x.val)⟫_ℂ‖^2 ≤
      8 * |t-s| * (⟪x.val,energy flow x⟫_ℂ).re := by
  rw [(mean_energy x).2]
  exact discriminate_form hn (mean_energy x).1 hA s t

theorem discriminate_real (x : ↥(GroupLaw.domain flow)) (hn : ‖x.val‖ = 1)
    {A : Pair.Op Space} (hA : ‖A‖ ≤ 1) (s t : ℝ) :
    ((⟪flow t x.val,A (flow t x.val)⟫_ℂ).re -
      (⟪flow s x.val,A (flow s x.val)⟫_ℂ).re)^2 ≤
      8 * |t-s| * (⟪x.val,energy flow x⟫_ℂ).re := by
  rw [← Complex.sub_re,← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans
    (discriminate x hn hA s t)

/-- Proximity to unit packets in two windows with disjoint interiors forces
a first-moment budget even without specifying any detector. -/
theorem localization_cost {x : Space}
    (hi : Integrable (fun r : ℝ => r * ‖fourier (embed x) r‖^2) volume)
    (hδ : 0 < δ)
    (h : ∀ t : ℝ, ∃ ξ : H, ‖ξ‖ = 1 ∧ Shift.Supported (Icc (t-δ) (t+δ)) ξ ∧
      ‖embed (flow t x) - ξ‖ ≤ α) :
    (max 0 (Real.sqrt 2-2*α))^2 / 4 ≤ δ * ∫ r : ℝ, r * ‖fourier (embed x) r‖^2 := by
  obtain ⟨ξ,hξ,hs,hx⟩ := h (-δ)
  obtain ⟨ζ,hζ,ht,hy⟩ := h δ
  have hz := separated_inner hs ht (by linarith)
  have hd : ‖ξ-ζ‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (ξ-ζ)),norm_sub_sq (𝕜 := ℂ),hz,hξ,hζ]
    norm_num
  have hm : max 0 (Real.sqrt 2-2*α) ≤ ‖flow δ x - flow (-δ) x‖ := by
    apply max_le (norm_nonneg _)
    rw [norm_sub_rev,← embed.norm_map,map_sub]
    have ha := norm_sub_le_norm_sub_add_norm_sub ξ (embed (flow (-δ) x)) ζ
    have hb := norm_sub_le_norm_sub_add_norm_sub (embed (flow (-δ) x)) (embed (flow δ x)) ζ
    rw [norm_sub_rev ξ (embed (flow (-δ) x))] at ha
    linarith only [ha,hb,hx,hy,hd]
  have he := flow_speed_moment x hi (-δ) δ
  rw [abs_of_pos (by linarith : 0 < δ - -δ)] at he
  linarith only [he,pow_le_pow_left₀ (le_max_left _ _) hm 2]

#print axioms discriminate_form
#print axioms discriminate
#print axioms discriminate_real
#print axioms localization_cost

end ADM.Slice.Hardy
