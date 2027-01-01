import Beats
import Departs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.MeanValue

/- Which constraints of relativity give time? In a universe that is the same at every place the constraint is a function `f` of the momenta. If `f` is steep somewhere, some state never comes back. -/
namespace Sloped
open Kasner MeasureTheory Filter Metric
open scoped Topology InnerProductSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {f : X → ℝ}

/-- A state that is not zero near `p₀`. -/
noncomputable def hill (μ : Measure X) (p₀ : X) : State μ := ⟨fun p => ((max 0 (1 - dist p p₀) : ℝ) : ℂ), by fun_prop,
  HasCompactSupport.intro (isCompact_closedBall p₀ 1) fun p hp => by
    rw [mem_closedBall, not_le] at hp
    rw [max_eq_left (by linarith), Complex.ofReal_zero]⟩

omit [NormedSpace ℝ X] [BorelSpace X] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
theorem hill_at (p₀ p : X) (h : dist p p₀ ≤ 1 / 2) : 1 / 2 ≤ ‖hill μ p₀ p‖ := by
  show 1 / 2 ≤ ‖((max 0 (1 - dist p p₀) : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact le_max_of_le_right (by linarith)

/-- How much the phase of the time `s` differs from one. -/
noncomputable def off (f : X → ℝ) (s : ℝ) (p : X) : ℝ := ‖phase (s * f p) - 1‖ ^ 2

omit [NormedSpace ℝ X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem off_cont (cf : Continuous f) (s : ℝ) : Continuous (off f s) := by
  have : Continuous fun p => phase (s * f p) := phase_cont.comp (continuous_const.mul cf)
  unfold off; fun_prop

theorem one_of (y : ℝ) (h : ∀ m : ℕ, phase (1 / ((m : ℝ) + 1) * y) = 1) : y = 0 := by
  obtain ⟨m, hm⟩ := exists_nat_gt |y|
  have h₁ := h m
  set z := 1 / ((m : ℝ) + 1) * y with hz
  unfold phase at h₁
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h₁
  have e : z = -(n * (2 * Real.pi)) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  have small : |z| < 1 := by
    rw [hz, abs_mul, abs_of_pos (by positivity), one_div, inv_mul_lt_iff₀ (by positivity)]; linarith
  have n0 : n = 0 := by
    by_contra q
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs q
    rw [e, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at small
    nlinarith [Real.two_le_pi]
  rw [n0, Int.cast_zero, zero_mul, neg_zero, hz] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

/-- **If the constraint is steep somewhere, some state never comes back.** Let `f` have, on some open set, a derivative different from zero in some direction `d`. -/
theorem away [μ.IsAddRightInvariant] (cf : Continuous f) {O : Set X} (oO : IsOpen O) {p₀ : X} (hp : p₀ ∈ O) (d : X) {f' : X → ℝ} (der : ∀ p ∈ O, HasDerivAt (fun a : ℝ => f (p + a • d)) (f' p) 0 ∧ f' p ≠ 0) :
    Beats.Away (flow cf) (LinearIsometry.id : State μ →ₗᵢ[ℂ] State μ) (hill μ p₀) := by
  intro s inf back
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.mp oO p₀ hp
  let ρ := min (1 / 2) (r / 2)
  have ρ0 : 0 < ρ := lt_min (by norm_num) (half_pos r0)
  let B := closedBall p₀ ρ
  let B' := closedBall p₀ (ρ / 2)
  have cB : IsCompact B := isCompact_closedBall _ _
  have cB' : IsCompact B' := isCompact_closedBall _ _
  have iB : ∀ n, IntegrableOn (off f (s n)) B μ := fun n => (off_cont cf _).continuousOn.integrableOn_compact cB
  -- On `B` the phases come close to one, because the state comes back.
  have I0 : Tendsto (fun n => ∫ p in B, off f (s n) p ∂μ) atTop (𝓝 0) := by
    have l : Tendsto (fun n => 4 * ‖flow cf (s n) (hill μ p₀) - hill μ p₀‖ ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.mp (AllOrNone.mem.mp back)).pow 2).const_mul 4
      simpa using this
    refine squeeze_zero (fun n => integral_nonneg fun p => by unfold off; positivity) (fun n => ?_) l
    rw [Kasner.sq, ← integral_const_mul]
    have w := (whole_sq (flow cf (s n) (hill μ p₀) - hill μ p₀)).const_mul 4
    refine (setIntegral_mono_on (iB n) w.integrableOn cB.measurableSet fun p hp => ?_).trans (setIntegral_le_integral w (Eventually.of_forall fun p => by positivity))
    have h := hill_at (μ := μ) p₀ p ((mem_closedBall.mp hp).trans (min_le_left _ _))
    rw [sub_at, flow_at, show phase (s n * f p) * hill μ p₀ p - hill μ p₀ p = (phase (s n * f p) - 1) * hill μ p₀ p by ring, norm_mul, mul_pow]
    have h2 : 1 / 4 ≤ ‖hill μ p₀ p‖ ^ 2 := by nlinarith
    unfold off
    nlinarith [sq_nonneg ‖phase (s n * f p) - 1‖]
  -- So they do after a small shift, and the difference of the two phases shows the slope of `f`.
  have slope : ∀ c : ℝ, ∀ᵐ p ∂(μ.restrict B'), phase (c * f' p) = 1 := fun c => by
    let a : ℕ → ℝ := fun n => c / s n
    have a0 : Tendsto a atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => |c| * |s n|⁻¹) (fun n => by show ‖c / s n‖ ≤ _; rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]) ?_
      simpa using inf.inv_tendsto_atTop.const_mul |c|
    let K : ℕ → X → ℝ := fun n p => ‖phase (s n * (f (p + a n • d) - f p)) - 1‖ ^ 2
    have cK : ∀ n, Continuous (K n) := fun n => by
      have : Continuous fun p => phase (s n * (f (p + a n • d) - f p)) := phase_cont.comp (by fun_prop)
      show Continuous fun p => ‖phase (s n * (f (p + a n • d) - f p)) - 1‖ ^ 2
      fun_prop
    have K4 : ∀ n p, K n p ≤ 4 := fun n p => by
      have := norm_sub_le (phase (s n * (f (p + a n • d) - f p))) 1
      rw [phase_norm, norm_one] at this
      show ‖_‖ ^ 2 ≤ 4
      nlinarith [norm_nonneg (phase (s n * (f (p + a n • d) - f p)) - 1)]
    have small : ∀ᶠ n in atTop, ‖a n • d‖ ≤ ρ / 2 := by
      have : Tendsto (fun n => ‖a n • d‖) atTop (𝓝 0) := by simpa using (a0.smul_const d).norm
      exact this.eventually_le_const (half_pos ρ0)
    have lim0 : Tendsto (fun n => ∫ p in B', K n p ∂μ) atTop (𝓝 0) := by
      have l : Tendsto (fun n => 4 * ∫ p in B, off f (s n) p ∂μ) atTop (𝓝 0) := by simpa using I0.const_mul 4
      refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun p => by positivity) (small.mono fun n hn => ?_) l
      let G : X → ℝ := B.indicator (off f (s n))
      have iG : Integrable G μ := (integrable_indicator_iff cB.measurableSet).mpr (iB n)
      have G0 : ∀ p, 0 ≤ G p := fun p => Set.indicator_nonneg (fun p _ => by unfold off; positivity) p
      have iS : Integrable (fun p => G (p + a n • d)) μ := iG.comp_add_right (a n • d)
      have le : ∀ p ∈ B', K n p ≤ 2 * G (p + a n • d) + 2 * G p := fun p hp => by
        have h₁ : p ∈ B := closedBall_subset_closedBall (by linarith) hp
        have h₂ : p + a n • d ∈ B := by
          rw [mem_closedBall, dist_eq_norm, show p + a n • d - p₀ = (p - p₀) + a n • d by abel]
          have := mem_closedBall.mp hp
          rw [dist_eq_norm] at this
          exact (norm_add_le _ _).trans (by linarith)
        simp only [G, Set.indicator_of_mem h₁, Set.indicator_of_mem h₂]
        show ‖phase (s n * (f (p + a n • d) - f p)) - 1‖ ^ 2 ≤ 2 * ‖phase (s n * f (p + a n • d)) - 1‖ ^ 2 + 2 * ‖phase (s n * f p) - 1‖ ^ 2
        have e : ‖phase (s n * (f (p + a n • d) - f p)) - 1‖ = ‖(phase (s n * f (p + a n • d)) - 1) - (phase (s n * f p) - 1)‖ := by
          have m : phase (s n * f (p + a n • d)) = phase (s n * (f (p + a n • d) - f p)) * phase (s n * f p) := by rw [← phase_add]; congr 1; ring
          rw [m, sub_sub_sub_cancel_right, ← sub_one_mul, norm_mul, phase_norm, mul_one]
        have t := norm_sub_le (phase (s n * f (p + a n • d)) - 1) (phase (s n * f p) - 1)
        rw [e]
        nlinarith [sq_nonneg (‖phase (s n * f (p + a n • d)) - 1‖ - ‖phase (s n * f p) - 1‖), norm_nonneg ((phase (s n * f (p + a n • d)) - 1) - (phase (s n * f p) - 1))]
      have i₂ : Integrable (fun p => 2 * G (p + a n • d) + 2 * G p) μ := (iS.const_mul 2).add (iG.const_mul 2)
      calc ∫ p in B', K n p ∂μ ≤ ∫ p in B', (2 * G (p + a n • d) + 2 * G p) ∂μ := setIntegral_mono_on ((cK n).continuousOn.integrableOn_compact cB') i₂.integrableOn cB'.measurableSet le
        _ ≤ ∫ p, (2 * G (p + a n • d) + 2 * G p) ∂μ := setIntegral_le_integral i₂ (Eventually.of_forall fun p => by have := G0 p; have := G0 (p + a n • d); positivity)
        _ = 4 * ∫ p in B, off f (s n) p ∂μ := by
          rw [integral_add (iS.const_mul 2) (iG.const_mul 2), integral_const_mul, integral_const_mul, integral_add_right_eq_self G, integral_indicator cB.measurableSet]; ring
    have pt : ∀ᵐ p ∂(μ.restrict B'), Tendsto (fun n => K n p) atTop (𝓝 (‖phase (c * f' p) - 1‖ ^ 2)) := by
      refine (ae_restrict_iff' cB'.measurableSet).mpr (Eventually.of_forall fun p hp => ?_)
      have pO : p ∈ O := hr (by
        have := mem_closedBall.mp hp
        have := min_le_right (1 / 2 : ℝ) (r / 2)
        rw [mem_ball]; show dist p p₀ < r
        have : ρ ≤ r / 2 := this
        linarith)
      have q : Tendsto (fun n => s n * (f (p + a n • d) - f p)) atTop (𝓝 (c * f' p)) := by
        have h := (der p pO).1
        rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
        have h := h.comp_tendsto a0
        have h' := (h.tendsto_div_nhds_zero).const_mul c
        rw [mul_zero] at h'
        have := h'.add_const (c * f' p)
        rw [zero_add] at this
        refine this.congr' ?_
        filter_upwards [inf.eventually_gt_atTop 0] with n hn
        have sn : s n ≠ 0 := abs_pos.mp hn
        by_cases c0 : c = 0
        · simp [c0, a]
        · simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul, a]
          field_simp
          ring
      have := (((phase_cont.tendsto _).comp q).sub_const 1).norm.pow 2
      exact this
    have dom := tendsto_integral_of_dominated_convergence (μ := μ.restrict B') (fun _ => (4 : ℝ)) (fun n => (cK n).aestronglyMeasurable)
      (continuous_const.continuousOn.integrableOn_compact cB') (fun n => Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact K4 n p) pt
    have z := tendsto_nhds_unique dom lim0
    have me : AEStronglyMeasurable (fun p => ‖phase (c * f' p) - 1‖ ^ 2) (μ.restrict B') := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (cK n).aestronglyMeasurable) pt
    have int : Integrable (fun p => ‖phase (c * f' p) - 1‖ ^ 2) (μ.restrict B') := by
      refine Integrable.mono' (g := fun _ => (4 : ℝ)) (continuous_const.continuousOn.integrableOn_compact cB') me (Eventually.of_forall fun p => ?_)
      have := norm_sub_le (phase (c * f' p)) 1
      rw [phase_norm, norm_one] at this
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg (phase (c * f' p) - 1)]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun p => by positivity) int).mp z] with p hp
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hp))
  have all : ∀ᵐ p ∂(μ.restrict B'), ∀ m : ℕ, phase (1 / ((m : ℝ) + 1) * f' p) = 1 := ae_all_iff.mpr fun m => slope _
  have none : ∀ᵐ p ∂(μ.restrict B'), False := by
    filter_upwards [all, ae_restrict_mem cB'.measurableSet] with p h hp
    have pO : p ∈ O := hr (by
      have := mem_closedBall.mp hp
      have : ρ ≤ r / 2 := min_le_right _ _
      rw [mem_ball]; linarith)
    exact (der p pO).2 (one_of _ h)
  rw [eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at none
  exact (measure_closedBall_pos μ p₀ (half_pos ρ0)).ne' none

/-- **Every smooth constraint gives time and law.** Take any constraint that is a function `f` of the momenta with a continuous derivative, and that holds only on a set without volume. Take any state that solves it. Then near every question with two or more "yes" states there is a question that tells time and law. -/
theorem time [μ.IsAddRightInvariant] (df : Differentiable ℝ f) (cd : Continuous (fderiv ℝ f)) (thin : μ {p | f p = 0} = 0) {ψ : State μ →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State μ, (∀ p, f p = 0 → x p = 0) → ψ x = 0) (k : ℕ) :
    Dense {c : Fin (k + 2) → State μ | Bare.Tells (flow df.continuous) LinearIsometry.id ψ c} := by
  have w := world (μ := μ) df.continuous on
  obtain ⟨p₀, d, hd⟩ : ∃ p₀ d, fderiv ℝ f p₀ d ≠ 0 := by
    by_contra h
    push_neg at h
    have const : ∀ p q, f p = f q := is_const_of_fderiv_eq_zero df fun p => ContinuousLinearMap.ext (h p)
    by_cases z : f 0 = 0
    · have : {p | f p = 0} = Set.univ := Set.eq_univ_of_forall fun p => (const p 0).trans z
      rw [this] at thin
      exact isOpen_univ.measure_ne_zero μ Set.univ_nonempty thin
    · exact ne (LinearMap.ext fun x => on x fun p hp => absurd ((const 0 p).trans hp) z)
  have oO : IsOpen {p | fderiv ℝ f p d ≠ 0} := isOpen_ne_fun (cd.clm_apply continuous_const) continuous_const
  have a := away (μ := μ) df.continuous oO (p₀ := p₀) hd d (f' := fun p => fderiv ℝ f p d) fun p hp => ⟨by
    have h : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • d) := by rw [zero_smul, add_zero]; exact (df p).hasFDerivAt
    have l : HasDerivAt (fun a : ℝ => p + a • d) d 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add p
    exact h.comp_hasDerivAt 0 l, hp⟩
  exact (Beats.exactly w (fun x => subset_closure ⟨x, rfl⟩) (Or.inl (long df.continuous on thin ne))).mp ⟨_, a⟩ k

#print axioms away
#print axioms time
end Sloped
