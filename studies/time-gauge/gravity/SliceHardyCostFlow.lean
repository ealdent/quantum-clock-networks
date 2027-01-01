import SliceHardyEnergyApprox

/-! # A first-moment speed bound on the positive-frequency translation space -/
noncomputable section
namespace ADM.Slice.Hardy
open Filter MeasureTheory Gowdy.Weyl GroupLaw
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000

theorem phase_distance (s t : ℝ) :
    ‖phase t - phase s‖ ≤ min 2 |t-s| := by
  have hd (r : ℝ) : HasDerivAt phase (phase r * Complex.I) r := by
    simpa only [phase, Complex.ofReal_one, one_mul] using
      ((hasDerivAt_id' r).ofReal_comp.mul_const Complex.I).cexp
  have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt)
    (C := 1) (fun x _ => by rw [norm_mul,phase_norm,Complex.norm_I,mul_one])
    (Set.mem_univ s) (Set.mem_univ t)
  rw [Real.norm_eq_abs, one_mul] at hm
  have hu : ‖phase t - phase s‖ ≤ 2 := (norm_sub_le _ _).trans
    (by rw [phase_norm,phase_norm]; norm_num)
  exact le_min hu hm

private theorem phase_cost (s t : ℝ) :
    ‖phase t - phase s‖^2 ≤ 2 * |t-s| := by
  rw [sq]
  exact mul_le_mul ((phase_distance s t).trans (min_le_left _ _))
    ((phase_distance s t).trans (min_le_right _ _)) (norm_nonneg _) (by norm_num)

/-- The first frequency moment suffices, even outside the strong generator domain. -/
theorem flow_speed_moment (x : Space)
    (hi : Integrable (fun r : ℝ => r * ‖fourier (embed x) r‖^2) volume) (s t : ℝ) :
    ‖flow t x - flow s x‖^2 ≤ 2 * |t-s| * (∫ r : ℝ, r * ‖fourier (embed x) r‖^2) := by
  obtain ⟨hm, he⟩ := fourier_mass (flow t x - flow s x)
  rw [← he, ← integral_const_mul]
  apply integral_mono_ae hm (hi.const_mul _)
  simp only [map_sub]
  filter_upwards [Lp.coeFn_sub (fourier (embed (flow t x))) (fourier (embed (flow s x))),
    fourier_flow t x, fourier_flow s x, (mem_iff _).mp x.property] with r h ht hs hp
  rw [h, Pi.sub_apply, ht, hs, ← sub_mul, norm_mul, mul_pow]
  rcases lt_or_ge r 0 with hr | hr
  · simp [hp hr]
  have he := phase_cost (-s*r) (-t*r)
  rw [show -t*r - -s*r = -(t-s)*r by ring, abs_mul, abs_neg, abs_of_nonneg hr,
    ← mul_assoc] at he
  rw [← mul_assoc _ r]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

/-- Energy here is the actual expectation of the positive translation generator. -/
theorem flow_speed_sq (x : ↥(domain flow)) (s t : ℝ) :
    ‖flow t x.val - flow s x.val‖^2 ≤
      2 * |t-s| * (⟪x.val, energy flow x⟫_ℂ).re := by
  have hd : HasDerivAt (fun r => flow r x.val) (GroupLaw.velocity flow x) 0 := domain_deriv x
  obtain ⟨hi, he⟩ := energy_formula (velocity_embed hd)
  rw [embed.inner_map_map] at he
  rw [energy_eq, inner_smul_right, Complex.I_mul_re, he]
  exact flow_speed_moment x.val hi s t

#print axioms flow_speed_moment
#print axioms flow_speed_sq
end ADM.Slice.Hardy
