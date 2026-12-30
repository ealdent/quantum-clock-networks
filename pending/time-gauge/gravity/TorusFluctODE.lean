import TorusFluctODEReading

/-!
# The imaginary first off-diagonal entry is a clock

For every sufficiently small positive `h`, the same interval and separation
constant work simultaneously for every pair of times in that interval.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter
open scoped Topology ComplexConjugate

variable {a T : ℝ} {R : Family}

private theorem separation_of_lt {f : ℝ → ℝ} {τ C s t : ℝ}
    (hd : ∀ u : ℝ, |u| ≤ τ → ∃ z, HasDerivAt f z u ∧ C ≤ |z|)
    (hs : |s| ≤ τ) (ht : |t| ≤ τ) (hst : s < t) :
    C * |t-s| ≤ |f t - f s| := by
  have hmem (u : ℝ) (hu : u ∈ Set.Icc s t) : |u| ≤ τ :=
    abs_le.mpr ⟨(abs_le.mp hs).1.trans hu.1, hu.2.trans (abs_le.mp ht).2⟩
  have hdiff (u : ℝ) (hu : u ∈ Set.Icc s t) : DifferentiableAt ℝ f u := by
    obtain ⟨z, hz, _⟩ := hd u (hmem u hu)
    exact hz.differentiableAt
  obtain ⟨u, hu, he⟩ := exists_deriv_eq_slope f hst
    (fun u hu => (hdiff u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hdiff u (Set.Ioo_subset_Icc_self hu)).differentiableWithinAt)
  obtain ⟨z, hz, hl⟩ := hd u (hmem u (Set.Ioo_subset_Icc_self hu))
  rw [← hz.deriv, he, abs_div, le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hst.ne'))] at hl
  exact hl

private theorem separation_of_slope {f : ℝ → ℝ} {τ C : ℝ}
    (hd : ∀ u : ℝ, |u| ≤ τ → ∃ z, HasDerivAt f z u ∧ C ≤ |z|)
    (s t : ℝ) (hs : |s| ≤ τ) (ht : |t| ≤ τ) :
    C * |t-s| ≤ |f t - f s| := by
  rcases lt_trichotomy s t with hst|hst|hst
  · exact separation_of_lt hd hs ht hst
  · simp [hst]
  · rw [abs_sub_comm t, abs_sub_comm (f t)]
    exact separation_of_lt hd ht hs hst

theorem Approx.reading_deriv (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ t : ℝ, |t| ≤ clockRadius a T → ∃ z : ℝ,
      HasDerivAt (fun u => (R h 0 1 u).im) z t ∧ |a| * b 0 / 2 ≤ |z| := by
  have hp := mul_pos (abs_pos.mpr ha) (b_pos 0)
  filter_upwards [H.uniform_deriv 0 1 (|a| * b 0 / 4) (by positivity)] with h hh
  intro t ht
  obtain ⟨z, hz, he⟩ := hh t (ht.trans (clockRadius_le a T))
  refine ⟨z.im, Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hz, ?_⟩
  have hi : |(deriv (solution a 0 1) t).im - z.im| ≤ |a| * b 0 / 4 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_sub_rev _ _).le.trans he)
  linarith [solution_slope_lower ht, abs_sub_abs_le_abs_sub (deriv (solution a 0 1) t).im z.im]

theorem Approx.separation_on (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s t : ℝ, |s| ≤ clockRadius a T → |t| ≤ clockRadius a T →
      |a| * b 0 / 2 * |t - s| ≤ |(R h 0 1 t).im - (R h 0 1 s).im| := by
  filter_upwards [H.reading_deriv ha] with h hh
  exact separation_of_slope hh

theorem Approx.separation (H : Approx a T R) (ha : a ≠ 0) (hT : 0 < T) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ s t : ℝ, |s| ≤ τ → |t| ≤ τ →
      |a| * b 0 / 2 * |t - s| ≤ |(R h 0 1 t).im - (R h 0 1 s).im| :=
  ⟨clockRadius a T, clockRadius_pos a hT, clockRadius_le a T, H.separation_on ha⟩

theorem Approx.injective (H : Approx a T R) (ha : a ≠ 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      Set.InjOn (fun t => (R h 0 1 t).im) (Set.Icc (-(clockRadius a T)) (clockRadius a T)) := by
  filter_upwards [H.separation_on ha] with h hh
  intro s hs t ht he
  have hl := hh s t (abs_le.mpr hs) (abs_le.mpr ht)
  change (R h 0 1 s).im = (R h 0 1 t).im at he
  rw [he, sub_self, abs_zero] at hl
  by_contra hne
  have hp := mul_pos (abs_pos.mpr ha) (b_pos 0)
  exact (not_lt.mpr hl) (mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))))

#print axioms Approx.reading_deriv
#print axioms Approx.separation_on
#print axioms Approx.separation
#print axioms Approx.injective

end ADM.Quantum.Osgood.Fluct
