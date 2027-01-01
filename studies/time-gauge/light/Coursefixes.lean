import Levelscourse

/- **The same with errors.** If a second law nearly gives the course of the matter during one round of the wave, then it is nearly the true law. The constant does not depend on the course. -/
namespace Coursefixes
open ContinuousLinearMap Mustturn Levelscourse Onehistory

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {h d : W →L[ℂ] W} {f : ℝ}

/-- Two waves with nearly the same strength give nearly the same course. -/
theorem near_course {σ σ' : ℝ} {ψ : ℝ → W} {M : ℝ → W ≃ₗᵢ[ℂ] W} (ev : Inlight.Evolves (fun _ => LinearIsometryEquiv.refl ℂ W) M (total h d f σ')) (sol : Solves h d f σ ψ) (len : ∀ t, ‖ψ t‖ = ‖ψ 0‖) {t : ℝ} (t0 : 0 ≤ t) : ‖ψ t - M t (ψ 0)‖ ≤ 2 * |σ - σ'| * ‖d‖ * ‖ψ 0‖ * t := by
  have cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t => (sol t).continuousAt
  have k := Coursetime.slip ev (fun _ => rfl) (y := ψ) (ρ := fun s => ((2 * (σ - σ') * Real.cos (f * s) : ℝ) : ℂ) • d (ψ s)) (fun s => by
    refine (sol s).congr_deriv ?_
    change _ = -Complex.I • (total h d f σ' s (ψ s) + _)
    rw [total, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    congr 1
    push_cast
    module) t0 ((by fun_prop : Continuous fun s => ‖((2 * (σ - σ') * Real.cos (f * s) : ℝ) : ℂ) • d (ψ s)‖).intervalIntegrable _ _)
  refine k.trans ?_
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := 2 * |σ - σ'| * ‖d‖ * ‖ψ 0‖) (f := fun s => ‖((2 * (σ - σ') * Real.cos (f * s) : ℝ) : ℂ) • d (ψ s)‖) fun s _ => by
    rw [norm_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
    have a := d.le_opNorm (ψ s)
    rw [len s] at a
    have c := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (f * s)) (by positivity : 0 ≤ 2 * |σ - σ'|)
    have := mul_le_mul c a (norm_nonneg _) (by positivity)
    linarith
  rw [sub_zero, abs_of_nonneg t0] at b
  exact (le_abs_self _).trans b

/-- What a second law leaves over at the time `t`. -/
noncomputable def over (f t : ℝ) (v : W) (L : (W →L[ℂ] W) × (W →L[ℂ] W)) : W := L.1 v + ((2 * Real.cos (f * t) : ℝ) : ℂ) • L.2 v

/-- **The course fixes the law, with errors.** The wave has a strength between `2 σ₀` and `2 σ₁`. If `M` and `D` leave over at most `ε` during one round of the wave, then both are at most a constant times `ε`. -/
theorem course_fixes (self : adjoint h = h) (sym : adjoint d = d) (f0 : 0 < f) {σ₀ σ₁ : ℝ} (σ0 : 0 < σ₀) (sharp : Sharp d) (free : Nothing h d) :
    ∃ c : ℝ, 0 < c ∧ ∀ σ ∈ Set.Icc σ₀ σ₁, ∀ ψ : ℝ → W, Solves h d f σ ψ → ∀ (L : (W →L[ℂ] W) × (W →L[ℂ] W)) (ε : ℝ), (∀ t ∈ Set.Ioo 0 (2 * Real.pi / f), ‖over f t (ψ t) L‖ ≤ ε) → c * ‖ψ 0‖ * ‖L‖ ≤ ε := by
  haveI : ProperSpace W := FiniteDimensional.proper ℂ W
  haveI : ProperSpace (W →L[ℂ] W) := FiniteDimensional.proper ℂ _
  set P := 2 * Real.pi / f with hP
  have P0 : 0 < P := by positivity
  choose M ev prop using fun σ => solution self sym f σ
  -- every solution comes from `M`
  have flow : ∀ σ ψ, Solves h d f σ ψ → ∀ t, 0 ≤ t → ψ t = M σ t (ψ 0) := fun σ ψ sol t t0 => by
    have k := Coursetime.slip (ev σ) (fun _ => rfl) (y := ψ) (ρ := fun _ => 0) (fun s => by
      refine (sol s).congr_deriv ?_
      rw [add_zero]
      rfl) t0 (by simp)
    simp only [norm_zero, intervalIntegral.integral_zero] at k
    exact sub_eq_zero.mp (norm_le_zero_iff.mp k)
  set K : Set (ℝ × W × ((W →L[ℂ] W) × (W →L[ℂ] W))) := Set.Icc σ₀ σ₁ ×ˢ Metric.sphere 0 1 ×ˢ Metric.sphere 0 1 with hK
  have cK : IsCompact K := isCompact_Icc.prod ((isCompact_sphere 0 1).prod (isCompact_sphere 0 1))
  have cM : ∀ t, 0 ≤ t → Continuous fun p : ℝ × W => M p.1 t p.2 := fun t t0 => by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have up : ∀ q : ℝ × W, ‖M q.1 t q.2 - M p.1 t p.2‖ ≤ 2 * |q.1 - p.1| * ‖d‖ * ‖q.2‖ * t + ‖q.2 - p.2‖ := fun q => by
      have a := near_course (ev p.1) (prop q.1 q.2).2 (fun t => by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]) t0
      simp only [(prop q.1 q.2).1] at a
      have e : M q.1 t q.2 - M p.1 t p.2 = (M q.1 t q.2 - M p.1 t q.2) + M p.1 t (q.2 - p.2) := by rw [map_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add a ?_)
      rw [LinearIsometryEquiv.norm_map]
    have c : Continuous fun q : ℝ × W => 2 * |q.1 - p.1| * ‖d‖ * ‖q.2‖ * t + ‖q.2 - p.2‖ := by fun_prop
    have lim := c.tendsto p
    simp only [sub_self, abs_zero, mul_zero, zero_mul, norm_zero, add_zero] at lim
    exact squeeze_zero (fun _ => norm_nonneg _) up lim
  set g : ℝ → (ℝ × W × ((W →L[ℂ] W) × (W →L[ℂ] W))) → ℝ := fun t p => ‖over f t (M p.1 t p.2.1) p.2.2‖ with hg
  have cg : ∀ t, 0 ≤ t → Continuous (g t) := fun t t0 => by
    have c1 : Continuous fun p : ℝ × W × ((W →L[ℂ] W) × (W →L[ℂ] W)) => M p.1 t p.2.1 := (cM t t0).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have c2 : Continuous fun p : ℝ × W × ((W →L[ℂ] W) × (W →L[ℂ] W)) => p.2.2.1 := by fun_prop
    have c3 : Continuous fun p : ℝ × W × ((W →L[ℂ] W) × (W →L[ℂ] W)) => p.2.2.2 := by fun_prop
    exact ((c2.clm_apply c1).add ((c3.clm_apply c1).const_smul _)).norm
  have cover : K ⊆ ⋃ t : Set.Ioo 0 P, {p | 0 < g t p} := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    rw [mem_sphere_zero_iff_norm] at h2 h3
    by_contra no
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at no
    have z := one_law self sym f0.ne' (σ0.trans_le h1.1).ne' sharp free (prop p.1 p.2.1).2 isOpen_Ioo (Set.nonempty_Ioo.mpr P0) (fun t _ z => by
      have := congrArg norm z
      rw [LinearIsometryEquiv.norm_map, h2, norm_zero] at this
      exact one_ne_zero this) (M := p.2.2.1) (D := p.2.2.2) fun t ht => norm_le_zero_iff.mp (no ⟨t, ht⟩)
    have : p.2.2 = 0 := Prod.ext z.1 z.2
    rw [this, norm_zero] at h3
    exact zero_ne_one h3
  obtain ⟨T, hT⟩ := cK.elim_finite_subcover _ (fun t : Set.Ioo 0 P => isOpen_lt continuous_const (cg t t.2.1.le)) cover
  have low : ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K, c ≤ ∑ t ∈ T, g t p := by
    rcases K.eq_empty_or_nonempty with none | some
    · exact ⟨1, one_pos, fun p hp => by rw [none] at hp; exact absurd hp (Set.notMem_empty p)⟩
    obtain ⟨p, hp, least⟩ := cK.exists_isMinOn some (continuous_finset_sum T fun t _ => cg t t.2.1.le).continuousOn
    refine ⟨_, ?_, fun q hq => least hq⟩
    obtain ⟨t, ht, pos⟩ := Set.mem_iUnion₂.mp (hT hp)
    exact Finset.sum_pos' (fun _ _ => norm_nonneg _) ⟨t, ht, pos⟩
  obtain ⟨c, c0, hc⟩ := low
  refine ⟨c / (T.card + 1), by positivity, fun σ hσ ψ sol L ε small => ?_⟩
  have ε0 : 0 ≤ ε := (norm_nonneg _).trans (small (P / 2) ⟨by positivity, by linarith⟩)
  by_cases v0 : ψ 0 = 0
  · rw [v0, norm_zero, mul_zero, zero_mul]; exact ε0
  by_cases L0 : L = 0
  · rw [L0, norm_zero, mul_zero]; exact ε0
  have n0 : ‖ψ 0‖ ≠ 0 := norm_ne_zero_iff.mpr v0
  have m0 : ‖L‖ ≠ 0 := norm_ne_zero_iff.mpr L0
  have k := hc (σ, ((‖ψ 0‖⁻¹ : ℝ) : ℂ) • ψ 0, ((‖L‖⁻¹ : ℝ) : ℂ) • L) ⟨hσ, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0], by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ m0]⟩
  have each : ∀ t ∈ T, g t (σ, ((‖ψ 0‖⁻¹ : ℝ) : ℂ) • ψ 0, ((‖L‖⁻¹ : ℝ) : ℂ) • L) ≤ ‖ψ 0‖⁻¹ * ‖L‖⁻¹ * ε := fun t _ => by
    have e : over f t (M σ t (((‖ψ 0‖⁻¹ : ℝ) : ℂ) • ψ 0)) (((‖L‖⁻¹ : ℝ) : ℂ) • L) = ((‖ψ 0‖⁻¹ * ‖L‖⁻¹ : ℝ) : ℂ) • over f t (ψ t) L := by
      rw [map_smul, ← flow σ ψ sol t t.2.1.le, over, over, Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul, map_smul]
      push_cast
      module
    change ‖over f t (M σ t (((‖ψ 0‖⁻¹ : ℝ) : ℂ) • ψ 0)) (((‖L‖⁻¹ : ℝ) : ℂ) • L)‖ ≤ _
    rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (small t t.2) (by positivity)
  have s := k.trans (Finset.sum_le_card_nsmul T _ _ each)
  rw [nsmul_eq_mul] at s
  have p0 : 0 < ‖ψ 0‖ * ‖L‖ := by positivity
  have s2 := mul_le_mul_of_nonneg_right s p0.le
  have e : (T.card : ℝ) * (‖ψ 0‖⁻¹ * ‖L‖⁻¹ * ε) * (‖ψ 0‖ * ‖L‖) = T.card * ε := by field_simp
  rw [e] at s2
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

#print axioms near_course
#print axioms course_fixes
end Coursefixes
