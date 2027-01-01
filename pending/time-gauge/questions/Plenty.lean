import Wide
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/- The theorem `kasner` for infinitely many "yes" states would say nothing if there were no such question in the universe of Kasner. Here is one. -/
namespace Plenty
open MeasureTheory Filter Kasner Departs Wide
open scoped InnerProductSpace Topology ComplexConjugate ENNReal

/-- The states of a rest with infinitely many states: a number for each `k`, with a finite sum of the squares. -/
abbrev Many := Lp ℂ 2 (Measure.count : Measure ℕ)

theorem everywhere {P : ℕ → Prop} (h : ∀ᵐ k ∂(Measure.count : Measure ℕ), P k) (k : ℕ) : P k := by
  by_contra n
  have a : (Measure.count : Measure ℕ) {k} ≤ 0 := (measure_mono (Set.singleton_subset_iff.mpr n)).trans (le_of_eq (ae_iff.mp h))
  rw [Measure.count_singleton] at a
  simp at a

theorem many_sq (a : Many) : ∑' k, ‖a k‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  have i : Integrable (fun k => ‖a k‖ ^ 2) (Measure.count : Measure ℕ) := (memLp_two_iff_integrable_sq_norm (Lp.memLp a).1).mp (Lp.memLp a)
  have e : ‖a‖ ^ 2 = ∫ k, ‖a k‖ ^ 2 ∂(Measure.count : Measure ℕ) := by
    have : ((‖a‖ ^ 2 : ℝ) : ℂ) = ((∫ k, ‖a k‖ ^ 2 ∂(Measure.count : Measure ℕ) : ℝ) : ℂ) := by
      have b : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← b, L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun k => ?_)
      show ⟪a k, a k⟫_ℂ = _
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    exact_mod_cast this
  rw [e, ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun k => by positivity), lintegral_count]
  exact tsum_congr fun k => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

section space
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

theorem all_sq (x : All μ) : ∫⁻ p, ‖x p‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [Wide.sq, ofReal_integral_eq_lintegral_ofReal (whole_sq x) (Eventually.of_forall fun k => by positivity)]
  exact lintegral_congr fun k => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

/-- States `b k` of length one that never meet, of which only finitely many are near any place, and on which `f` is bounded by one, are the "yes" states of a question. -/
theorem question {f : X → ℝ} (cf : Continuous f) (b : ℕ → All μ) (one : ∀ k, ‖b k‖ = 1) (apart : ∀ p, ∃ k₀, ∀ k, k ≠ k₀ → b k p = 0) (fin : LocallyFinite fun k => Function.support (b k)) (low : ∀ k p, b k p ≠ 0 → |f p| ≤ 1) :
    ∃ e : Many →ₗᵢ[ℂ] Dom μ f, ∀ a p k₀, (∀ k, k ≠ k₀ → b k p = 0) → (e a).1 p = a k₀ * b k₀ p := by
  let F : Many → X → ℂ := fun a p => ∑ᶠ k, a k * b k p
  have at_p : ∀ a p k₀, (∀ k, k ≠ k₀ → b k p = 0) → F a p = a k₀ * b k₀ p := fun a p k₀ h => finsum_eq_single _ k₀ fun k hk => by rw [h k hk, mul_zero]
  have cont : ∀ a, Continuous (F a) := fun a => continuous_finsum (fun k => continuous_const.mul (b k).2.1) (fin.subset fun k p hp => right_ne_zero_of_mul hp)
  have len : ∀ a, ∫⁻ p, ‖F a p‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖a‖ ^ 2) := fun a => by
    have : ∀ p, ‖F a p‖ₑ ^ 2 = ∑' k, ‖a k‖ₑ ^ 2 * ‖b k p‖ₑ ^ 2 := fun p => by
      obtain ⟨k₀, h⟩ := apart p
      rw [at_p a p k₀ h, tsum_eq_single k₀ fun k hk => by rw [h k hk]; simp, enorm_mul, mul_pow]
    simp only [this]
    rw [lintegral_tsum fun k => (((b k).2.1.enorm.measurable.pow_const 2).const_mul _).aemeasurable, ← many_sq]
    refine tsum_congr fun k => ?_
    rw [lintegral_const_mul _ (((b k).2.1.enorm.measurable).pow_const 2), all_sq, one]; simp
  have mem : ∀ a, MemLp (F a) 2 μ := fun a => (memLp_two_iff_integrable_sq_norm (cont a).aestronglyMeasurable).mpr ⟨((cont a).norm.pow 2).aestronglyMeasurable, by
    show ∫⁻ p, ‖‖F a p‖ ^ 2‖ₑ ∂μ < ⊤
    have : ∀ p, ‖‖F a p‖ ^ 2‖ₑ = ‖F a p‖ₑ ^ 2 := fun p => by rw [enorm_pow, enorm_norm]
    simp only [this, len]
    exact ENNReal.ofReal_lt_top⟩
  let G : Many → All μ := fun a => ⟨F a, cont a, mem a⟩
  have dom : ∀ a, G a ∈ Dom μ f := fun a => by
    refine (mem a).of_le_mul (c := 1) (((Complex.measurable_ofReal.comp_aemeasurable cf.measurable.aemeasurable).mul (cont a).measurable.aemeasurable).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    obtain ⟨k₀, h⟩ := apart p
    show ‖(f p : ℂ) * F a p‖ ≤ 1 * ‖F a p‖
    by_cases z : b k₀ p = 0
    · rw [at_p a p k₀ h, z]; simp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (low k₀ p z) (norm_nonneg _)
  let E : Many →ₗ[ℂ] Dom μ f :=
    { toFun := fun a => ⟨G a, dom a⟩
      map_add' := fun a a' => Subtype.ext (Wide.ext fun p => by
        obtain ⟨k₀, h⟩ := apart p
        show F _ p = F _ p + F _ p
        rw [at_p _ p k₀ h, at_p _ p k₀ h, at_p _ p k₀ h, everywhere (Lp.coeFn_add a a') k₀]; exact add_mul _ _ _)
      map_smul' := fun z a => Subtype.ext (Wide.ext fun p => by
        obtain ⟨k₀, h⟩ := apart p
        show F _ p = z * F _ p
        rw [at_p _ p k₀ h, at_p _ p k₀ h, everywhere (Lp.coeFn_smul z a) k₀]; exact mul_assoc _ _ _) }
  refine ⟨⟨E, fun a => ?_⟩, fun a p k₀ h => at_p a p k₀ h⟩
  have h := (all_sq (G a)).symm.trans (len a)
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
end space

/-- The state of the rest that is `1` at `k` and zero elsewhere. -/
noncomputable def unit (k : ℕ) : Many := indicatorConstLp 2 (MeasurableSet.singleton k) (by simp) (1 : ℂ)

theorem unit_inner (k : ℕ) (a : Many) : ⟪unit k, a⟫_ℂ = a k := by
  unfold unit
  rw [L2.inner_indicatorConstLp_one, integral_singleton]; simp

theorem unit_at (k j : ℕ) : unit k j = if j = k then 1 else 0 := by
  have := everywhere (indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.singleton k) (hμs := by simp) (c := (1 : ℂ)) (μ := (Measure.count : Measure ℕ))) j
  unfold unit
  rw [this]
  by_cases h : j = k <;> simp [h]

theorem orthonormal : Orthonormal ℂ unit := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [unit_inner, unit_at]

/-- There are infinitely many independent states of the rest. -/
theorem endless : ¬FiniteDimensional ℂ Many := fun _ => by
  have := orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- No state of the rest is at right angles to zero only. -/
theorem two (u : Many) : ∃ v : Many, v ≠ 0 ∧ ⟪u, v⟫_ℂ = 0 := by
  by_cases h : u 0 = 0
  · exact ⟨unit 0, orthonormal.ne_zero 0, by rw [← inner_conj_symm, unit_inner, h, map_zero]⟩
  · refine ⟨conj (u 1) • unit 0 - conj (u 0) • unit 1, fun z => h ?_, ?_⟩
    · have := congrArg (fun v => ⟪unit 1, v⟫_ℂ) z
      simp only [inner_sub_right, inner_smul_right, inner_zero_right] at this
      rw [unit_inner, unit_inner, unit_at, unit_at] at this
      simpa using this
    · have e : ∀ k, ⟪u, unit k⟫_ℂ = conj (u k) := fun k => by rw [← inner_conj_symm, unit_inner]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, e, e]; ring

/-- **There is such a question.** In the universe of Kasner there is a state that obeys the equation of relativity, and a question with infinitely many "yes" states, that finds a state `φ` of the rest that is not zero. So the
    theorem `kasner` applies to it. -/
theorem plenty (n : ℕ) : ∃ (ψ : Dom (vol n) (cone n) →ₗ[ℂ] ℂ) (e : Many →ₗᵢ[ℂ] Dom (vol n) (cone n)) (φ : Many), ψ ≠ 0 ∧ (∀ x : Dom (vol n) (cone n), (∀ p, cone n p = 0 → x.1 p = 0) → ψ x = 0) ∧ (∀ v, ⟪φ, v⟫_ℂ = ψ (e v)) ∧ φ ≠ 0 := by
  -- Small regions around the places `q k`, which lie on a ray of light.
  let d : Momenta n := (Pi.single 0 1, 1)
  let q : ℕ → Momenta n := fun k => ((k : ℝ) + 1) • d
  have on : ∀ k, cone n (q k) = 0 := fun k => by
    have := (direction n).1 0 ((k : ℝ) + 1)
    rw [zero_add] at this
    show cone n (((k : ℝ) + 1) • d) = 0
    rw [this]; simp [cone]
  have nd : ‖d‖ = 1 := by
    refine le_antisymm (max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_) (by simp [d])) (le_trans (by simp [d]) (le_max_right _ _))
    by_cases h : i = 0
    · subst h; simp [d]
    · simp [d, Pi.single_eq_of_ne h]
  have dq : ∀ k j, dist (q k) (q j) = |(k : ℝ) - j| := fun k j => by
    show dist (((k : ℝ) + 1) • d) (((j : ℝ) + 1) • d) = _
    rw [dist_eq_norm, ← sub_smul, norm_smul, nd, mul_one, Real.norm_eq_abs]; congr 1; ring
  have dq1 : ∀ {k j}, k ≠ j → 1 ≤ dist (q k) (q j) := fun {k j} h => by
    rw [dq]
    have : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast h))
    exact_mod_cast this
  have small : ∀ k, ∃ r > 0, r ≤ 1 / 4 ∧ ∀ p, dist p (q k) < r → |cone n p| ≤ 1 := fun k => by
    obtain ⟨r, r0, h⟩ := Metric.continuousAt_iff.mp ((cone_cont n).continuousAt (x := q k)) 1 one_pos
    refine ⟨min r (1 / 4), lt_min r0 (by norm_num), min_le_right _ _, fun p hp => ?_⟩
    have := h (hp.trans_le (min_le_left _ _))
    rw [on, Real.dist_eq, sub_zero] at this
    exact this.le
  choose r r0 r1 low using small
  let g : ℕ → Momenta n → ℂ := fun k p => ((max 0 (1 - dist p (q k) / r k) : ℝ) : ℂ)
  have cg : ∀ k, Continuous (g k) := fun k => Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const _)))
  have out : ∀ k p, g k p ≠ 0 → dist p (q k) < r k := fun k p h => by
    by_contra l; push_neg at l
    have : 1 ≤ dist p (q k) / r k := (one_le_div (r0 k)).mpr l
    exact h (by simp only [g]; rw [max_eq_left (by linarith)]; simp)
  have sg : ∀ k, HasCompactSupport (g k) := fun k => HasCompactSupport.intro (isCompact_closedBall (q k) (r k)) fun p hp => by
    by_contra h
    exact hp (Metric.mem_closedBall.mpr (out k p h).le)
  let B : ℕ → All (vol n) := fun k => ⟨g k, cg k, (cg k).memLp_of_hasCompactSupport (sg k)⟩
  have gq : ∀ k, g k (q k) = 1 := fun k => by simp [g]
  have B0 : ∀ k, ‖B k‖ ≠ 0 := fun k => norm_ne_zero_iff.mpr fun h => by
    have a : g k (q k) = 0 := congrArg (fun x : All (vol n) => x (q k)) h
    rw [gq] at a; exact one_ne_zero a
  let b : ℕ → All (vol n) := fun k => ((‖B k‖ : ℂ))⁻¹ • B k
  have b_at : ∀ k p, b k p = ((‖B k‖ : ℂ))⁻¹ * g k p := fun _ _ => rfl
  have near : ∀ k p, b k p ≠ 0 → dist p (q k) < r k := fun k p h => out k p (right_ne_zero_of_mul (b_at k p ▸ h))
  obtain ⟨e, he⟩ := question (cone_cont n) b (fun k => by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (B0 k)]) (fun p => by
    by_cases h : ∃ k₀, b k₀ p ≠ 0
    · obtain ⟨k₀, h⟩ := h
      refine ⟨k₀, fun k hk => by_contra fun h' => ?_⟩
      have a := dq1 hk
      have b₁ := near k p h'
      have b₂ := near k₀ p h
      have := dist_triangle_left (q k) (q k₀) p
      linarith [r1 k, r1 k₀]
    · push_neg at h
      exact ⟨0, fun k _ => h k⟩) (fun p => by
    refine ⟨Metric.ball p 1, Metric.ball_mem_nhds p one_pos, (Set.finite_le_nat ⌈‖p‖ + 2⌉₊).subset fun k hk => ?_⟩
    obtain ⟨x, hx, hp⟩ := hk
    have a := near k x hx
    have c : ‖q k‖ = k + 1 := by
      show ‖((k : ℝ) + 1) • d‖ = _
      rw [norm_smul, nd, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have t : ‖q k‖ ≤ ‖p‖ + 2 := by
      have h₁ := dist_triangle_left (q k) p x
      have h₂ := norm_le_norm_add_norm_sub' (q k) p
      rw [Metric.mem_ball] at hp
      rw [dist_eq_norm] at h₁
      linarith [r1 k]
    have : (k : ℝ) ≤ ⌈‖p‖ + 2⌉₊ := by linarith [Nat.le_ceil (‖p‖ + 2)]
    exact_mod_cast this) (fun k p h => low k p (near k p h))
  let ψ : Dom (vol n) (cone n) →ₗ[ℂ] ℂ := { toFun := fun x => x.1 (q 0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have b0 : b 0 (q 0) ≠ 0 := by rw [b_at, gq, mul_one]; exact inv_ne_zero (by exact_mod_cast B0 0)
  have val : ∀ v, ψ (e v) = v 0 * b 0 (q 0) := fun v => he v (q 0) 0 fun k hk => by
    by_contra h
    have := near k (q 0) h
    linarith [dq1 (Ne.symm hk), r1 k]
  refine ⟨ψ, e, conj (b 0 (q 0)) • unit 0, fun z => ?_, fun x h => h _ (on 0), fun v => ?_, smul_ne_zero ((map_ne_zero _).mpr b0) (orthonormal.ne_zero 0)⟩
  · have := val (unit 0)
    rw [z, unit_at] at this
    simp at this
    exact b0 this.symm
  · rw [inner_smul_left, unit_inner, Complex.conj_conj, val, mul_comm]

#print axioms question
#print axioms endless
#print axioms two
#print axioms plenty
end Plenty
