import Accord

/- **Which operators are the hands, and where their zero points are.** On this page nobody says it. Each part of the universe has many operators. The state decides which of them agree with each other, with which zero points, and how much each part takes part. No time and no law of change is used on this page. -/
namespace Unasked
open scoped InnerProductSpace ComplexConjugate
open Accord

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {ι : Type*} [Fintype ι]

/-- The number of size one that turns `z` onto the positive real numbers. -/
noncomputable def toward (z : ℂ) : ℂ := if z = 0 then 1 else conj z / ‖z‖

theorem toward_norm (z : ℂ) : ‖toward z‖ = 1 := by
  unfold toward
  split_ifs with h
  · simp
  · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)]

theorem toward_mul (z : ℂ) : toward z * z = ‖z‖ := by
  unfold toward
  split_ifs with h
  · simp [h]
  · have n : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff n]
    ring

/-- The same hands with new zero points: each hand is turned so that it agrees with `x` as well as it can. -/
noncomputable def tuned (a : ι → V →L[ℂ] V) (Ψ x : V) : ι → V →L[ℂ] V := fun i => toward ⟪x, a i Ψ⟫_ℂ • a i

omit [Fintype ι] in
theorem tuned_norm (a : ι → V →L[ℂ] V) (Ψ x : V) (i : ι) : ‖tuned a Ψ x i‖ = ‖a i‖ := by
  rw [tuned, norm_smul, toward_norm, one_mul]

theorem tuned_shown (a : ι → V →L[ℂ] V) (Ψ x : V) : shown (tuned a Ψ x) Ψ x = (((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖⟪x, a i Ψ⟫_ℂ‖ : ℝ) : ℂ) := by
  simp only [shown, tuned, ContinuousLinearMap.smul_apply, inner_smul_right, toward_mul]
  push_cast
  rfl

/-- **The zero points come from the state.** Take any hands and any thing `x`. Turn each hand so that it agrees with `x` as well as it can. Then the pairs of hands agree at least with the square of the average size of the agreement of a single hand with `x`. -/
theorem zero_points (a : ι → V →L[ℂ] V) (Ψ : V) {x : V} (hx : ‖x‖ ≤ 1) : ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖⟪x, a i Ψ⟫_ℂ‖) ^ 2 ≤ accord (tuned a Ψ x) Ψ := by
  have p : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖⟪x, a i Ψ⟫_ℂ‖ := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine needed _ Ψ hx p (le_of_eq ?_)
  rw [tuned_shown, Complex.norm_real, Real.norm_of_nonneg p]

/-- **Unequal weights are not needed.** Let the hands have any weights `r`, as an eigenvector of the matrix of all pairs has. If the weighted sum has a squared length of at least `ε N` times the sum of the squared weights, then the same hands with equal weights and with new zero points agree in pairs with at least `ε²`. The zero points are those that fit the weighted sum best. -/
theorem from_weights (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) {Ψ : V} (hΨ : ‖Ψ‖ = 1) (r : ι → ℂ) (hr : 0 < ∑ i, ‖r i‖ ^ 2) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ε * Fintype.card ι * ∑ i, ‖r i‖ ^ 2 ≤ ‖∑ i, r i • a i Ψ‖ ^ 2) : ∃ x : V, ‖x‖ ≤ 1 ∧ ε ^ 2 ≤ accord (tuned a Ψ x) Ψ := by
  rcases isEmpty_or_nonempty ι with e | e
  · simp at hr
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨y, hy⟩ : ∃ y : V, y = ∑ i, r i • a i Ψ := ⟨_, rfl⟩
  rw [← hy] at h
  obtain ⟨x, hxd⟩ : ∃ x : V, x = ((‖y‖⁻¹ : ℝ) : ℂ) • y := ⟨_, rfl⟩
  have x1 : ‖x‖ ≤ 1 := by
    rw [hxd, norm_smul, Complex.norm_real, norm_inv, norm_norm]
    rcases eq_or_ne ‖y‖ 0 with h0 | h0
    · simp [h0]
    · rw [inv_mul_cancel₀ h0]
  have A : ‖y‖ ≤ ∑ i, ‖r i‖ * ‖⟪x, a i Ψ⟫_ℂ‖ := by
    have e : ⟪x, y⟫_ℂ = ((‖y‖ : ℝ) : ℂ) := by
      rw [hxd, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
      rcases eq_or_ne ‖y‖ 0 with h0 | h0
      · simp [h0]
      · push_cast
        have : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
        field_simp
        rfl
    calc ‖y‖ = ‖⟪x, y⟫_ℂ‖ := by rw [e, Complex.norm_real, norm_norm]
      _ = ‖∑ i, r i * ⟪x, a i Ψ⟫_ℂ‖ := by rw [hy, inner_sum]; simp only [inner_smul_right]
      _ ≤ ∑ i, ‖r i * ⟪x, a i Ψ⟫_ℂ‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_mul]
  have C : ∀ i, ‖⟪x, a i Ψ⟫_ℂ‖ ≤ 1 := fun i => by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) x (a i Ψ)
    have h2 := (a i).le_of_opNorm_le (ha i) Ψ
    rw [hΨ, mul_one] at h2
    nlinarith [norm_nonneg x, norm_nonneg (a i Ψ)]
  have B := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖r i‖) (fun i => ‖⟪x, a i Ψ⟫_ℂ‖)
  have D : ∑ i, ‖⟪x, a i Ψ⟫_ℂ‖ ^ 2 ≤ ∑ i, ‖⟪x, a i Ψ⟫_ℂ‖ := Finset.sum_le_sum fun i _ => by nlinarith [C i, norm_nonneg ⟪x, a i Ψ⟫_ℂ]
  have E : ε * Fintype.card ι ≤ ∑ i, ‖⟪x, a i Ψ⟫_ℂ‖ := by
    have F : ε * Fintype.card ι * ∑ i, ‖r i‖ ^ 2 ≤ (∑ i, ‖⟪x, a i Ψ⟫_ℂ‖) * ∑ i, ‖r i‖ ^ 2 := by
      rw [mul_comm (∑ i, ‖⟪x, a i Ψ⟫_ℂ‖)]
      exact h.trans ((pow_le_pow_left₀ (norm_nonneg _) A 2).trans (B.trans (mul_le_mul_of_nonneg_left D hr.le)))
    exact le_of_mul_le_mul_right F hr
  refine ⟨x, x1, le_trans ?_ (zero_points a Ψ x1)⟩
  gcongr
  rw [le_inv_mul_iff₀ p]
  linarith

theorem accord_eq (a : ι → V →L[ℂ] V) (Ψ : V) : accord a Ψ = ‖∑ i, a i Ψ‖ ^ 2 / (Fintype.card ι : ℝ) ^ 2 := by
  rw [← mean_sq, mean_apply, norm_smul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow, div_eq_inv_mul]

section matrix
variable {α : Type*} [Fintype α]

/-- The operator of part `i` that has the coefficients `y i` in the list `b i` of operators of this part. -/
noncomputable def mix (b : ι → α → V →L[ℂ] V) (y : ι → α → ℂ) : ι → V →L[ℂ] V := fun i => ∑ k, y i k • b i k

omit [Fintype ι] in
theorem mix_smul (b : ι → α → V →L[ℂ] V) (y : ι → α → ℂ) (c : ι → ℂ) (i : ι) : mix b (fun i k => c i * y i k) i = c i • mix b y i := by
  simp only [mix, Finset.smul_sum, mul_smul]

/-- **The hands from the matrix of all pairs.** Each part has a list `b i` of operators, and nothing says which of them is a hand. Let `y` be any coefficients, for instance an eigenvector of the matrix of the numbers `⟪b i k Ψ, b j l Ψ⟫`. If this matrix has on `y` at least the value `ε N` times the squared length of `y`, then every part has an operator of size at most one in the span of its list such that the pairs of these operators agree with at least `ε²`. -/
theorem matrix (b : ι → α → V →L[ℂ] V) (synth : ∀ i (z : α → ℂ), ‖∑ k, z k • b i k‖ ≤ √(∑ k, ‖z k‖ ^ 2)) {Ψ : V} (hΨ : ‖Ψ‖ = 1) (y : ι → α → ℂ) (hy : 0 < ∑ i, ∑ k, ‖y i k‖ ^ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ε * Fintype.card ι * ∑ i, ∑ k, ‖y i k‖ ^ 2 ≤ ‖∑ i, mix b y i Ψ‖ ^ 2) : ∃ z : ι → α → ℂ, (∀ i, ‖mix b z i‖ ≤ 1) ∧ ε ^ 2 ≤ accord (mix b z) Ψ := by
  obtain ⟨r, hr⟩ : ∃ r : ι → ℝ, r = fun i => √(∑ k, ‖y i k‖ ^ 2) := ⟨_, rfl⟩
  have r0 : ∀ i, 0 ≤ r i := fun i => by rw [hr]; exact Real.sqrt_nonneg _
  have rs : ∀ i, r i ^ 2 = ∑ k, ‖y i k‖ ^ 2 := fun i => by rw [hr]; exact Real.sq_sqrt (Finset.sum_nonneg fun k _ => by positivity)
  have sy : ∀ i, ‖mix b y i‖ ≤ r i := fun i => by rw [hr]; exact synth i (y i)
  obtain ⟨a, had⟩ : ∃ a : ι → V →L[ℂ] V, a = fun i => (((r i)⁻¹ : ℝ) : ℂ) • mix b y i := ⟨_, rfl⟩
  have a1 : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    rw [had]
    simp only [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (r0 i)]
    rcases eq_or_lt_of_le (r0 i) with h0 | h0
    · simp [← h0]
    · rw [inv_mul_le_iff₀ h0, mul_one]
      exact sy i
  have back : ∀ i, ((r i : ℝ) : ℂ) • a i = mix b y i := fun i => by
    rw [had]
    rcases eq_or_lt_of_le (r0 i) with h0 | h0
    · have := sy i
      rw [← h0] at this
      simp [← h0, norm_le_zero_iff.mp this]
    · simp only [smul_smul]
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ h0.ne', Complex.ofReal_one, one_smul]
  have e1 : ∑ i, ‖((r i : ℝ) : ℂ)‖ ^ 2 = ∑ i, ∑ k, ‖y i k‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_of_nonneg (r0 i), rs]
  have e2 : ∑ i, ((r i : ℝ) : ℂ) • a i Ψ = ∑ i, mix b y i Ψ := Finset.sum_congr rfl fun i _ => by rw [← back i]; rfl
  obtain ⟨x, -, hx⟩ := from_weights a a1 hΨ (fun i => ((r i : ℝ) : ℂ)) (by rw [e1]; exact hy) hε (by rw [e1, e2]; exact h)
  have e3 : tuned a Ψ x = mix b fun i k => (toward ⟪x, a i Ψ⟫_ℂ * (((r i)⁻¹ : ℝ) : ℂ)) * y i k := by
    funext i
    rw [mix_smul b y (fun i => toward ⟪x, a i Ψ⟫_ℂ * (((r i)⁻¹ : ℝ) : ℂ)) i, tuned, had, smul_smul]
  refine ⟨_, fun i => ?_, by rw [← e3]; exact hx⟩
  rw [← e3, tuned_norm]
  exact a1 i

/-- **And back.** If every operator of size at most one in the span of a list has squared coefficients that sum to at most `d`, then hands from the lists that agree in pairs with `c` give the matrix of all pairs a value of at least `c N / d` times the squared length of their coefficients. -/
theorem matrix_needed (b : ι → α → V →L[ℂ] V) {d : ℝ} (anal : ∀ i (z : α → ℂ), ‖∑ k, z k • b i k‖ ≤ 1 → ∑ k, ‖z k‖ ^ 2 ≤ d) (Ψ : V) (z : ι → α → ℂ) (hz : ∀ i, ‖mix b z i‖ ≤ 1) :
    accord (mix b z) Ψ * Fintype.card ι * ∑ i, ∑ k, ‖z i k‖ ^ 2 ≤ d * ‖∑ i, mix b z i Ψ‖ ^ 2 := by
  rcases isEmpty_or_nonempty ι with e | e
  · simp
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have t : ∑ i, ∑ k, ‖z i k‖ ^ 2 ≤ Fintype.card ι * d := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => anal i (z i) (hz i)
    simpa using this
  rw [accord_eq, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have s : 0 ≤ ‖∑ i, mix b z i Ψ‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left t (mul_nonneg s p.le)]
end matrix

section share
/-- **How many parts are clocks.** Let the pairs of hands agree with `c`. The agreement of a single hand with the average hand is at most `√c`, and it is `c` on average. So at least the share `√c / 2` of all parts agree with the average hand by `c / 2` or more. -/
theorem counted (a : ι → V →L[ℂ] V) (ha : ∀ i, ‖a i‖ ≤ 1) {Ψ : V} (hΨ : ‖Ψ‖ = 1) [DecidablePred fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re] :
    √(accord a Ψ) / 2 * Fintype.card ι ≤ (Finset.univ.filter fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re).card := by
  rcases isEmpty_or_nonempty ι with e | e
  · simp
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have m : ‖mean a Ψ‖ = √(accord a Ψ) := by rw [← mean_sq, Real.sqrt_sq (norm_nonneg _)]
  have s0 := Real.sqrt_nonneg (accord a Ψ)
  have sq : √(accord a Ψ) * √(accord a Ψ) = accord a Ψ := Real.mul_self_sqrt (accord_nonneg a Ψ)
  have tot : ∑ i, (⟪mean a Ψ, a i Ψ⟫_ℂ).re = Fintype.card ι * accord a Ψ := by
    have : ⟪mean a Ψ, mean a Ψ⟫_ℂ = (Fintype.card ι : ℂ)⁻¹ * ∑ i, ⟪mean a Ψ, a i Ψ⟫_ℂ := (shown_eq a Ψ (mean a Ψ)).symm
    have k := congrArg Complex.re this
    rw [inner_self_eq_norm_sq_to_K, show ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum] at k
    have k' : ‖mean a Ψ‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, (⟪mean a Ψ, a i Ψ⟫_ℂ).re := by
      rw [← k]
      norm_cast
    rw [mean_sq] at k'
    rw [k']
    field_simp
  have each : ∀ i, (⟪mean a Ψ, a i Ψ⟫_ℂ).re ≤ √(accord a Ψ) := fun i => by
    have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (mean a Ψ) (a i Ψ))
    have h2 := (a i).le_of_opNorm_le (ha i) Ψ
    rw [hΨ, mul_one] at h2
    rw [m] at h1
    nlinarith [norm_nonneg (a i Ψ)]
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re) fun i => (⟪mean a Ψ, a i Ψ⟫_ℂ).re
  have up : ∑ i ∈ Finset.univ.filter (fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re), (⟪mean a Ψ, a i Ψ⟫_ℂ).re ≤ (Finset.univ.filter fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re).card * √(accord a Ψ) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.filter fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re) => each i
    simpa using this
  have down : ∑ i ∈ Finset.univ.filter (fun i => ¬ accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re), (⟪mean a Ψ, a i Ψ⟫_ℂ).re ≤ Fintype.card ι * (accord a Ψ / 2) := by
    have := Finset.sum_le_sum fun i (hi : i ∈ Finset.univ.filter fun i => ¬ accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re) => (not_le.mp (Finset.mem_filter.mp hi).2).le
    refine this.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    · exact div_nonneg (accord_nonneg a Ψ) two_pos.le
    · exact_mod_cast Finset.card_le_univ _
  rcases eq_or_lt_of_le s0 with z | z
  · rw [← z]
    simp
  · have : Fintype.card ι * accord a Ψ / 2 ≤ (Finset.univ.filter fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re).card * √(accord a Ψ) := by linarith
    have q' : (Fintype.card ι * (√(accord a Ψ) / 2)) * √(accord a Ψ) = Fintype.card ι * accord a Ψ / 2 := by linear_combination ((Fintype.card ι : ℝ) / 2) * sq
    have q : (Fintype.card ι * (√(accord a Ψ) / 2)) * √(accord a Ψ) ≤ (Finset.univ.filter fun i => accord a Ψ / 2 ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re).card * √(accord a Ψ) := by linarith
    have := le_of_mul_le_mul_right q z
    linarith

/-- **In the best choice every hand is the best one of its part.** Let each part have a set `C i` of operators that may be its hand, closed under turning. If no choice from these sets agrees better in pairs than the choice `a`, then no operator of part `i` agrees with the average hand better than `a i` does. In particular, if `a i` does not agree with the average hand, nothing in part `i` does. -/
theorem settled {C : ι → Set (V →L[ℂ] V)} (turnable : ∀ i, ∀ b ∈ C i, ∀ s : ℂ, ‖s‖ = 1 → s • b ∈ C i) {a : ι → V →L[ℂ] V} (ha : ∀ i, a i ∈ C i) {Ψ : V}
    (top : ∀ a' : ι → V →L[ℂ] V, (∀ i, a' i ∈ C i) → accord a' Ψ ≤ accord a Ψ) (i : ι) {b : V →L[ℂ] V} (hb : b ∈ C i) : ‖⟪mean a Ψ, b Ψ⟫_ℂ‖ ≤ (⟪mean a Ψ, a i Ψ⟫_ℂ).re := by
  classical
  haveI : Nonempty ι := ⟨i⟩
  have p : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have n : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  obtain ⟨b', hb'⟩ : ∃ b' : V →L[ℂ] V, b' = toward ⟪mean a Ψ, b Ψ⟫_ℂ • b := ⟨_, rfl⟩
  have mem : ∀ j, Function.update a i b' j ∈ C j := fun j => by
    by_cases e : j = i
    · subst e
      rw [Function.update_self, hb']
      exact turnable j b hb _ (toward_norm _)
    · rw [Function.update_of_ne e]
      exact ha j
  have t := top _ mem
  have e : mean (Function.update a i b') Ψ = mean a Ψ + (Fintype.card ι : ℂ)⁻¹ • (b' Ψ - a i Ψ) := by
    rw [mean_apply, mean_apply, ← smul_add]
    congr 1
    have : ∀ j, Function.update a i b' j Ψ = Function.update (fun j => a j Ψ) i (b' Ψ) j := fun j => by
      by_cases e : j = i
      · subst e; simp
      · simp [Function.update_of_ne e]
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_update_of_mem (Finset.mem_univ i), ← Finset.add_sum_erase Finset.univ (fun j => a j Ψ) (Finset.mem_univ i)]
    simp only [Finset.sdiff_singleton_eq_erase]
    abel
  rw [← mean_sq, ← mean_sq, e, @norm_add_sq ℂ] at t
  have r : RCLike.re ⟪mean a Ψ, (Fintype.card ι : ℂ)⁻¹ • (b' Ψ - a i Ψ)⟫_ℂ = (Fintype.card ι : ℝ)⁻¹ * (‖⟪mean a Ψ, b Ψ⟫_ℂ‖ - (⟪mean a Ψ, a i Ψ⟫_ℂ).re) := by
    rw [inner_smul_right, inner_sub_right, hb', ContinuousLinearMap.smul_apply, inner_smul_right, toward_mul, show ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    simp
  rw [r] at t
  have q : 0 ≤ ‖(Fintype.card ι : ℂ)⁻¹ • (b' Ψ - a i Ψ)‖ ^ 2 := by positivity
  have : (Fintype.card ι : ℝ)⁻¹ * (‖⟪mean a Ψ, b Ψ⟫_ℂ‖ - (⟪mean a Ψ, a i Ψ⟫_ℂ).re) ≤ 0 := by linarith
  have := nonpos_of_mul_nonpos_right this (inv_pos.mpr p)
  linarith
end share

#print axioms toward_norm
#print axioms toward_mul
#print axioms tuned_norm
#print axioms tuned_shown
#print axioms zero_points
#print axioms from_weights
#print axioms accord_eq
#print axioms mix_smul
#print axioms matrix
#print axioms matrix_needed
#print axioms counted
#print axioms settled
end Unasked
