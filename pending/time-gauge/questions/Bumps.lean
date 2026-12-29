import Levels
import Departs

/- The theorem `bare` for the expanding universe of Kasner. Its energy operator takes all positive values, and it never comes back. -/
namespace Bumps
open MeasureTheory Kasner Typical Departs

variable {Z : Type*} [PseudoMetricSpace Z] [ProperSpace Z] [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] {f : Z → ℝ}

/-- A state with an almost sharp energy. -/
theorem bump (c : Continuous f) {p₀ : Z} {ε : ℝ} (ε0 : 0 < ε) : ∃ u : State μ, ‖u‖ = 1 ∧ ∀ p, u p ≠ 0 → |f p - f p₀| < ε := by
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp c.continuousAt ε ε0
  let x : State μ := ⟨fun p => ((max 0 (r - dist p p₀) : ℝ) : ℂ), Complex.continuous_ofReal.comp (by fun_prop), HasCompactSupport.intro (isCompact_closedBall p₀ r) fun p hp => by
    rw [Metric.mem_closedBall, not_le] at hp
    rw [max_eq_left (by linarith), Complex.ofReal_zero]⟩
  have at_ : ∀ p, x p = ((max 0 (r - dist p p₀) : ℝ) : ℂ) := fun _ => rfl
  have x0 : x ≠ 0 := fun h => by
    have := at_ p₀
    rw [h, dist_self, sub_zero, max_eq_right r0.le] at this
    exact r0.ne' (Complex.ofReal_eq_zero.mp this.symm)
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, fun p hp => ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr x0)]
  · rw [smul_at, at_] at hp
    have : max 0 (r - dist p p₀) ≠ 0 := fun h => hp (by rw [h, Complex.ofReal_zero, mul_zero])
    have : dist p p₀ < r := by
      by_contra q; push_neg at q
      exact this (max_eq_left (by linarith))
    exact hr this

/-- Every value of `f` is a value of the energy. -/
theorem level (c : Continuous f) (p₀ : Z) : Levels.Level (LinearIsometry.id : State μ →ₗᵢ[ℂ] State μ) (energy c) (f p₀) := fun ε ε0 => by
  obtain ⟨u, one, near⟩ := bump (μ := μ) c (p₀ := p₀) ε0
  refine ⟨u, one, ?_⟩
  have := Kasner.bound (x := energy c u - (f p₀ : ℂ) • u) (y := u) ε0.le fun p => by
    show ‖(f p : ℂ) * u p - (f p₀ : ℂ) * u p‖ ≤ ε * ‖u p‖
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases z : u p = 0
    · rw [z, norm_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (near p z).le (norm_nonneg _)
  rwa [one, mul_one] at this

theorem levels (n : ℕ) : {l | Levels.Level (LinearIsometry.id : State (vol n) →ₗᵢ[ℂ] State (vol n)) (energy (cone_cont n)) l}.Infinite := by
  refine (Set.Ioi_infinite (0 : ℝ)).mono fun x (x0 : 0 < x) => ?_
  have e : cone n (Pi.single 0 (√x), 0) = x := by
    show (∑ i, (Pi.single 0 (√x) : Fin (n + 1) → ℝ) i ^ 2) - (0 : ℝ) ^ 2 = x
    rw [Finset.sum_eq_single 0 (fun i _ h => by rw [Pi.single_eq_of_ne h]; ring) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, Real.sq_sqrt x0.le]; ring
  have := level (μ := vol n) (cone_cont n) (Pi.single 0 (√x), 0)
  rwa [e] at this

/-- **In the expanding universe of Kasner, the bare set of questions fixes the time and the law.** Take any state that obeys the equation of relativity `∑ y i ^ 2 = p ^ 2`. Near every question with `k + 2` "yes" states there is a question
    that sees time, and for which the following holds. Let somebody know nothing but the set of the questions, without order and without numbers, and how much each two of them differ. Every time `t'` that they can give to the questions,
    with a symmetry `V'` of the universe that moves the questions along in this time, is the time `t` up to the zero point, the unit and the direction, and `V'` does the same as the symmetry of the energy operator, up to a number, to
    every state with a sharp reading. -/
theorem kasner (n k : ℕ) {ψ : State (vol n) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State (vol n), (∀ p, cone n p = 0 → x p = 0) → ψ x = 0) :
    Dense {q : Fin (k + 2) → State (vol n) | Time (flow (cone_cont n)) LinearIsometry.id ψ q ∧
      ∀ (R : Type) (t : R → ℝ), Function.Bijective t → ∀ (κ : ℝ) (t' : R → ℝ) (E' : ℝ → State (vol n) →ₗ[ℂ] State (vol n)) (V' : ℝ → State (vol n) →ₗᵢ[ℂ] State (vol n)),
        Solely.Account (fun r => ask (flow (cone_cont n)) LinearIsometry.id q (t r)) (fun a b => ‖Untold.asked (flow (cone_cont n)) LinearIsometry.id q (t a) - Untold.asked (flow (cone_cont n)) LinearIsometry.id q (t b)‖) κ t' E' V' →
          ∃ b s : ℝ, s ≠ 0 ∧ (∀ r, t' r = b + s * t r) ∧ ∃ z : ℝ → ℂ, ∀ x y φ, ask (flow (cone_cont n)) LinearIsometry.id q y φ = φ → V' (s * x) φ = z x • flow (cone_cont n) x φ} :=
  Levels.bare (world (μ := vol n) (cone_cont n) on) (fun x => subset_closure ⟨x, rfl⟩) (cone_leaves n) ne (levels n) k

#print axioms bump
#print axioms level
#print axioms levels
#print axioms kasner
end Bumps
