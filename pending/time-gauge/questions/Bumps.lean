import Bare
import Tones
import Departs

/- In the expanding universe of Kasner there is a question for which only numbers commute with what the questions do to the rest. So almost every question fixes the time and the law, without help from outside. -/
namespace Bumps
open MeasureTheory Filter Kasner Typical Boundless Enough Bare Departs Matrix
open scoped InnerProductSpace Topology ComplexConjugate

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

omit [ProperSpace Z] in
/-- The symmetry does to such a state almost the same as a number. -/
theorem nearly (c : Continuous f) {u : State μ} {l ε : ℝ} (ε0 : 0 ≤ ε) (h : ∀ p, u p ≠ 0 → |f p - l| < ε) (s : ℝ) : ‖flow c s u - phase (s * l) • u‖ ≤ 4 * (|s| * ε) * ‖u‖ := by
  refine bound (by positivity) fun p => ?_
  have e : (flow c s u - phase (s * l) • u) p = (phase (s * (f p - l)) - 1) * phase (s * l) * u p := by
    rw [sub_at, flow_at, smul_at, sub_mul, ← phase_add, show s * (f p - l) + s * l = s * f p by ring]; ring
  by_cases z : u p = 0
  · rw [e, z, mul_zero, norm_zero, mul_zero]
  rw [e, norm_mul, norm_mul, phase_norm, mul_one]
  refine mul_le_mul_of_nonneg_right ((phase_one _).trans ?_) (norm_nonneg _)
  rw [abs_mul]
  have := mul_le_mul_of_nonneg_left (h p z).le (abs_nonneg s)
  linarith

omit [ProperSpace Z] in
/-- The products of states with almost sharp energies. -/
theorem products_lim (c : Continuous f) {N : Type*} [DecidableEq N] {l : N → ℝ} (inj : Function.Injective l) {u : ℕ → N → State μ} (one : ∀ n a, ‖u n a‖ = 1) (near : ∀ n a p, u n a p ≠ 0 → |f p - l a| < 1 / ((n : ℝ) + 1)) (a b : N) (s : ℝ) :
    Tendsto (fun n => ⟪u n a, flow c s (u n b)⟫_ℂ) atTop (𝓝 (if a = b then phase (s * l b) else 0)) := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have first : Tendsto (fun n => ⟪u n a, flow c s (u n b) - phase (s * l b) • u n b⟫_ℂ) atTop (𝓝 0) := by
    have g : Tendsto (fun n : ℕ => 4 * (|s| * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by simpa using (small.const_mul |s|).const_mul 4
    refine squeeze_zero_norm (fun n => ?_) g
    have a' := norm_inner_le_norm (𝕜 := ℂ) (u n a) (flow c s (u n b) - phase (s * l b) • u n b)
    have b' := nearly c (by positivity) (near n b) s
    rw [one, one_mul] at a'
    rw [one, mul_one] at b'
    exact a'.trans b'
  have second : ∀ᶠ n : ℕ in atTop, phase (s * l b) * ⟪u n a, u n b⟫_ℂ = if a = b then phase (s * l b) else 0 := by
    by_cases h : a = b
    · subst h
      refine Eventually.of_forall fun n => ?_
      rw [if_pos rfl, inner_self_eq_norm_sq_to_K, one]; simp
    · have d : 0 < |l a - l b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr fun e => h (inj e)))
      filter_upwards [small.eventually_lt_const d] with n hn
      rw [if_neg h, inner_eq]
      have : (fun p => conj (u n a p) * u n b p) = fun _ => 0 := funext fun p => by
        by_contra q
        have h₁ := near n a p fun z => q (by simp [z])
        have h₂ := near n b p fun z => q (by simp [z])
        have := abs_sub_le (l a) (f p) (l b)
        rw [abs_sub_comm (l a) (f p)] at this
        linarith
      rw [this, integral_zero, mul_zero]
  have := first.add (tendsto_const_nhds.congr' (second.mono fun _ h => h.symm))
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [inner_sub_right, inner_smul_right, sub_add_cancel]

/-- **There is such a question**, if the energy operator takes all positive values. -/
theorem found (c : Continuous f) (all : ∀ x : ℝ, 0 < x → ∃ p, f p = x) (k : ℕ) : ∃ q : Fin (k + 2) → State μ, Good 0 (products (flow c) LinearIsometry.id q) := by
  let e : Option (Fin (k + 2)) → ℕ := fun a => a.elim 0 fun i => i + 1
  have ie : Function.Injective e := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h (by simp [e])
    · exact absurd h (by simp [e])
    · have : (i : ℕ) + 1 = j + 1 := h
      exact congrArg some (Fin.ext (by omega))
  let l : Option (Fin (k + 2)) → ℝ := fun a => 3 ^ e a
  have il : Function.Injective l := fun a b h => ie (pow_right_injective₀ (by norm_num : (0 : ℝ) < 3) (by norm_num) h)
  have ex : ∀ (n : ℕ) (a : Option (Fin (k + 2))), ∃ u : State μ, ‖u‖ = 1 ∧ ∀ p, u p ≠ 0 → |f p - l a| < 1 / ((n : ℝ) + 1) := fun n a => by
    obtain ⟨p, hp⟩ := all (l a) (by positivity)
    rw [← hp]
    exact bump c (by positivity)
  choose u one near' using ex
  let q : ℕ → Fin (k + 2) → State μ := fun n i => u n (some i) + u n none
  have lim : ∀ s, Tendsto (fun n => products (flow c) LinearIsometry.id (q n) s) atTop (𝓝 (Tones.model l s)) := fun s => by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have p := products_lim c il one near'
    have := ((p (some i) (some j) s).add (p (some i) none s)).add ((p none (some j) s).add (p none none s))
    rw [Tones.model_at]
    simp only [Option.some.injEq, reduceCtorEq, if_false, if_true, add_zero, zero_add] at this
    have e' : (if i = j then phase (s * l (some j)) else 0) = if i = j then phase (s * l (some i)) else 0 := by
      by_cases h : i = j
      · rw [h]
      · rw [if_neg h, if_neg h]
    rw [e'] at this
    refine this.congr fun n => ?_
    show _ = ⟪u n (some i) + u n none, flow c s (u n (some j) + u n none)⟫_ℂ
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  obtain ⟨n, hn⟩ := (Enough.near (Tones.good (Tones.powers e ie)) lim).exists
  exact ⟨q n, hn⟩

/-- **In the expanding universe of Kasner, the bare set of questions fixes the time and the law.** Take any state that obeys the equation of relativity `∑ y i ^ 2 = p ^ 2`. Near every question with `k + 2` "yes" states there is a question
    that sees time, and for which the following holds. Let somebody know nothing but the set of the questions, without order and without numbers, and how much each two of them differ. Every time `t'` that they can give to the questions,
    with a symmetry `V'` of the universe that moves the questions along in this time, is the time `t` up to the zero point, the unit and the direction, and `V'` does the same as the symmetry of the energy operator, up to a number, to
    every state with a sharp reading. And every change of description that keeps the questions is a number on what the clock shows: not even the basis of the rest is left to choose. -/
theorem kasner (n k : ℕ) {ψ : State (vol n) →ₗ[ℂ] ℂ} (ne : ψ ≠ 0) (on : ∀ x : State (vol n), (∀ p, cone n p = 0 → x p = 0) → ψ x = 0) :
    Dense {q : Fin (k + 2) → State (vol n) | Time (flow (cone_cont n)) LinearIsometry.id ψ q ∧
      (∀ (R : Type) (t : R → ℝ), Function.Bijective t → ∀ (κ : ℝ) (t' : R → ℝ) (E' : ℝ → State (vol n) →ₗ[ℂ] State (vol n)) (V' : ℝ → State (vol n) →ₗᵢ[ℂ] State (vol n)),
        Solely.Account (fun r => ask (flow (cone_cont n)) LinearIsometry.id q (t r)) (fun a b => ‖Untold.asked (flow (cone_cont n)) LinearIsometry.id q (t a) - Untold.asked (flow (cone_cont n)) LinearIsometry.id q (t b)‖) κ t' E' V' →
          ∃ b s : ℝ, s ≠ 0 ∧ (∀ r, t' r = b + s * t r) ∧ ∃ z : ℝ → ℂ, ∀ x y φ, ask (flow (cone_cont n)) LinearIsometry.id q y φ = φ → V' (s * x) φ = z x • flow (cone_cont n) x φ) ∧
        ∀ W : State (vol n) →L[ℂ] State (vol n), (∀ t x, W (ask (flow (cone_cont n)) LinearIsometry.id q t x) = ask (flow (cone_cont n)) LinearIsometry.id q t (W x)) →
          ∃ z : ℂ, ∀ Ψ t, ask (flow (cone_cont n)) LinearIsometry.id q t (W Ψ) = z • ask (flow (cone_cont n)) LinearIsometry.id q t Ψ} := by
  have w := world (μ := vol n) (cone_cont n) on
  have th : vol n {p | cone n p = 0} = 0 := thin (g := fun y : Fin (n + 1) → ℝ => ∑ i, y i ^ 2) (by fun_prop)
  obtain ⟨a, ha⟩ := found (μ := vol n) (cone_cont n) (fun x x0 => ⟨(Pi.single 0 (√x), 0), by
    show (∑ i, (Pi.single 0 (√x) : Fin (n + 1) → ℝ) i ^ 2) - (0 : ℝ) ^ 2 = x
    rw [Finset.sum_eq_single 0 (fun i _ h => by rw [Pi.single_eq_of_ne h]; ring) (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, Real.sq_sqrt x0.le]; ring⟩) k
  refine (almost (fun x => subset_closure ⟨x, rfl⟩) (long (cone_cont n) on th ne) (varied (cone_cont n) on th ne) ha).1.mono fun q hq => ?_
  have t := time w hq.1
  exact ⟨t, fixed w (cone_leaves n) t hq.1.1 hq.2⟩

#print axioms bump
#print axioms nearly
#print axioms products_lim
#print axioms found
#print axioms kasner
end Bumps
