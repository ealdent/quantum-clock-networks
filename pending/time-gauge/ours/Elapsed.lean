import Mathlib.Analysis.InnerProductSpace.Adjoint

/- **Time from durations.** Between two recorded events every clock has gone some way: its duration. A duration is the difference of two records, so it does not change with any outside time, whatever the rate of the clock is, and it is a number on a line. Here `x = D_A Ψ` is what the duration `D_A` of clock `A` makes of the state `Ψ` of the whole. All that is used is that these are vectors with inner products, so the same holds for several pairs of events at once, with the sum of their inner products. -/
namespace Elapsed
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}

/-- The rate of the clock with the duration `x` in units of the clock with the duration `y`. It is a number that belongs to the pair. -/
noncomputable def rate (x y : E) : ℂ := ⟪y, x⟫_ℂ / ((‖y‖ ^ 2 : ℝ) : ℂ)

/-- The scatter of the pair: how much of the duration `x` is not a multiple of the duration `y`. It is zero exactly if the pair agrees fully. -/
noncomputable def scatter (x y : E) : ℝ := ‖x‖ ^ 2 - ‖⟪y, x⟫_ℂ‖ ^ 2 / ‖y‖ ^ 2

/-- **How well one clock can stand for another.** If `c` is used as the rate of `x` in units of `y`, the error is exactly the scatter of the pair plus what `c` differs from the rate of the pair. -/
theorem fit (x y : E) (c : ℂ) : ‖x - c • y‖ ^ 2 = scatter x y + ‖c - rate x y‖ ^ 2 * ‖y‖ ^ 2 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [scatter]
  have n : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  have e : (⟪x, c • y⟫_ℂ).re = (c * conj ⟪y, x⟫_ℂ).re := by rw [inner_smul_right, inner_conj_symm]
  rw [@norm_sub_sq ℂ, RCLike.re_eq_complex_re, e, norm_smul, mul_pow, scatter, rate, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  field_simp
  ring

theorem scatter_eq (x y : E) : scatter x y = ‖x - rate x y • y‖ ^ 2 := by
  rw [fit]; simp

theorem scatter_nonneg (x y : E) : 0 ≤ scatter x y := by
  rw [scatter_eq]; positivity

/-- No rate does better than the rate of the pair. -/
theorem best (x y : E) (c : ℂ) : scatter x y ≤ ‖x - c • y‖ ^ 2 := by
  rw [fit]; nlinarith [sq_nonneg (‖c - rate x y‖ * ‖y‖)]

/-- **The rate comes out.** If any number `c` serves as the rate of `x` in units of `y` up to an error `ε`, then `c` is the rate of the pair up to `ε / ‖y‖`. One pair of events with a duration `y` that is not zero is enough. -/
theorem rate_unique {x y : E} {c : ℂ} {ε : ℝ} (h : ‖x - c • y‖ ≤ ε) : ‖c - rate x y‖ * ‖y‖ ≤ ε := by
  have e0 : 0 ≤ ε := (norm_nonneg _).trans h
  have := fit x y c
  have s := scatter_nonneg x y
  have q : (‖c - rate x y‖ * ‖y‖) ^ 2 ≤ ε ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) e0 two_ne_zero).mp q

/-- **One time exactly if the pairs agree.** There is a time `τ` of which the duration of every clock is a multiple, exactly if every pair of clocks agrees fully. The multiples are the rates. Nothing about the rates goes in. -/
theorem common (d : ι → E) : (∃ τ : E, ∃ r : ι → ℂ, ∀ A, d A = r A • τ) ↔ ∀ A B, ‖⟪d A, d B⟫_ℂ‖ = ‖d A‖ * ‖d B‖ := by
  constructor
  · rintro ⟨τ, r, h⟩ A B
    rw [h A, h B, inner_smul_left, inner_smul_right, norm_mul, norm_mul, inner_self_eq_norm_sq_to_K, norm_smul, norm_smul]
    simp
    ring
  · intro h
    by_cases z : ∃ B, d B ≠ 0
    · obtain ⟨B, hB⟩ := z
      refine ⟨d B, fun A => rate (d A) (d B), fun A => ?_⟩
      have n : ‖d B‖ ≠ 0 := norm_ne_zero_iff.mpr hB
      have : ‖d A - rate (d A) (d B) • d B‖ ^ 2 = 0 := by
        rw [← scatter_eq, scatter, h B A]
        field_simp
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this))
    · refine ⟨0, fun _ => 0, fun A => ?_⟩
      rw [smul_zero]
      by_contra hA
      exact z ⟨A, hA⟩

/-- **The time is unique up to its unit.** Two times of which all durations are multiples are multiples of each other, and the rates change by the same number. Durations have no zero point. -/
theorem unique {d : ι → E} {τ τ' : E} {r r' : ι → ℂ} (h : ∀ A, d A = r A • τ) (h' : ∀ A, d A = r' A • τ') {A₀ : ι} (run : d A₀ ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ τ' = c • τ ∧ ∀ A, r A = c * r' A := by
  have a : r A₀ ≠ 0 := fun z => run (by rw [h, z, zero_smul])
  have a' : r' A₀ ≠ 0 := fun z => run (by rw [h', z, zero_smul])
  have t : τ ≠ 0 := fun z => run (by rw [h, z, smul_zero])
  have e : τ' = (r A₀ / r' A₀) • τ := by
    rw [div_eq_inv_mul, mul_smul, ← h, h', smul_smul, inv_mul_cancel₀ a', one_smul]
  refine ⟨r A₀ / r' A₀, div_ne_zero a a', e, fun A => ?_⟩
  have := (h A).symm.trans (h' A)
  rw [e, smul_smul] at this
  have k : (r A - r' A * (r A₀ / r' A₀)) • τ = 0 := by rw [sub_smul, this, sub_self]
  rcases smul_eq_zero.mp k with k | k
  · rw [mul_comm]; exact sub_eq_zero.mp k
  · exact absurd k t

/-- **If there is a time, the pair agrees.** Suppose some `τ` gives the duration `x` up to `ε` with the rate `a`, and the duration `y` up to `δ` with the rate `b ≠ 0`. Then the scatter of the pair is at most `(ε + |a / b| δ)²`. -/
theorem must {x y τ : E} {a b : ℂ} {ε δ : ℝ} (hx : ‖x - a • τ‖ ≤ ε) (hy : ‖y - b • τ‖ ≤ δ) (hb : b ≠ 0) : scatter x y ≤ (ε + ‖a / b‖ * δ) ^ 2 := by
  have e : x - (a / b) • y = (x - a • τ) - (a / b) • (y - b • τ) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ a hb]; abel
  have : ‖x - (a / b) • y‖ ≤ ε + ‖a / b‖ * δ := by
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add hx ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  exact (best x y (a / b)).trans (pow_le_pow_left₀ (norm_nonneg _) this 2)

/-- **Otherwise there are two times.** If the pair does not agree fully, then a time that is exactly the time of the one clock misses the other, with every rate, by at least the scatter of the pair, which is then not zero. -/
theorem two {x y τ : E} {b : ℂ} (hy : y = b • τ) (hb : b ≠ 0) (less : ‖⟪y, x⟫_ℂ‖ < ‖y‖ * ‖x‖) (a : ℂ) : 0 < scatter x y ∧ scatter x y ≤ ‖x - a • τ‖ ^ 2 := by
  constructor
  · have y0 : 0 < ‖y‖ := by
      rcases (norm_nonneg y).lt_or_eq with p | p
      · exact p
      · rw [← p, zero_mul] at less; exact absurd less (not_lt.mpr (norm_nonneg _))
    rw [scatter, sub_pos, div_lt_iff₀ (by positivity)]
    have := pow_lt_pow_left₀ less (norm_nonneg _) two_ne_zero
    nlinarith
  · have := must (x := x) (y := y) (τ := τ) (a := a) (b := b) (ε := ‖x - a • τ‖) (δ := 0) le_rfl (by rw [hy, sub_self, norm_zero]) hb
    simpa using this

/-- **The clocks together.** For durations `v i` and any `τ`, the mean square distance of the durations from `τ` is the mean square length of the durations, minus the square of the length of their average, plus the square of the distance of `τ` from the average. So the average is the best common duration, and if all `v i` have length one, it misses them by exactly `1 - c` on average, where `c` is the average agreement of the pairs. -/
theorem spread [Fintype ι] [Nonempty ι] (v : ι → E) (τ : E) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖v i - τ‖ ^ 2 = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖v i‖ ^ 2 - ‖(Fintype.card ι : ℂ)⁻¹ • ∑ i, v i‖ ^ 2 + ‖τ - (Fintype.card ι : ℂ)⁻¹ • ∑ i, v i‖ ^ 2 := by
  have N : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have N' : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast N.ne'
  set m : E := (Fintype.card ι : ℂ)⁻¹ • ∑ i, v i with hm
  have s : ∑ i, v i = (Fintype.card ι : ℂ) • m := by rw [hm, smul_smul, mul_inv_cancel₀ N', one_smul]
  have c : ∑ i, (⟪v i, τ⟫_ℂ).re = Fintype.card ι * (⟪m, τ⟫_ℂ).re := by
    rw [← Complex.re_sum, ← sum_inner, s, inner_smul_left]; simp
  have c' : ∑ i, (⟪v i, m⟫_ℂ).re = Fintype.card ι * ‖m‖ ^ 2 := by
    rw [← Complex.re_sum, ← sum_inner, s, inner_smul_left, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  have e : ∑ i, ‖v i - τ‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 - 2 * (Fintype.card ι * (⟪m, τ⟫_ℂ).re) + Fintype.card ι * ‖τ‖ ^ 2 := by
    rw [← c, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : (Fintype.card ι : ℝ) * ‖τ‖ ^ 2 = ∑ _i : ι, ‖τ‖ ^ 2 := by simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [@norm_sub_sq ℂ]; rfl
  have t : ‖τ - m‖ ^ 2 = ‖τ‖ ^ 2 - 2 * (⟪m, τ⟫_ℂ).re + ‖m‖ ^ 2 := by
    have k : (⟪τ, m⟫_ℂ).re = (⟪m, τ⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) τ m
    rw [@norm_sub_sq ℂ, ← k]; rfl
  rw [e, t]
  field_simp
  ring

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- **The rate is a real number** if the two durations are observables that can be measured together. -/
theorem rate_real {D D' : V →L[ℂ] V} (self : ∀ v w, ⟪D v, w⟫_ℂ = ⟪v, D w⟫_ℂ) (self' : ∀ v w, ⟪D' v, w⟫_ℂ = ⟪v, D' w⟫_ℂ) (comm : D * D' = D' * D) (Ψ : V) : (rate (D Ψ) (D' Ψ)).im = 0 := by
  have g : conj ⟪D' Ψ, D Ψ⟫_ℂ = ⟪D' Ψ, D Ψ⟫_ℂ := by
    have c : D (D' Ψ) = D' (D Ψ) := congrArg (fun T : V →L[ℂ] V => T Ψ) comm
    rw [inner_conj_symm, self, c, ← self']
  rw [rate, Complex.div_ofReal_im, Complex.conj_eq_iff_im.mp g, zero_div]

/-- **Whatever depends on the duration by one clock depends in the same way on the duration by the other.** If the durations are proportional in the state `Ψ` and can be measured together, all their powers are proportional as well: `D^n Ψ = ρ^n D'^n Ψ`. So for every other thing `S` and every polynomial `f`, `⟪S Ψ, f(D) Ψ⟫ = ⟪S Ψ, f(ρ D') Ψ⟫`. -/
theorem powers {D D' : V →L[ℂ] V} (comm : D * D' = D' * D) {Ψ : V} {ρ : ℂ} (h : D Ψ = ρ • D' Ψ) (n : ℕ) : (D ^ n) Ψ = ρ ^ n • (D' ^ n) Ψ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have c : D ^ n * D' = D' * D ^ n := ((show Commute D D' from comm).pow_left n).eq
    have c' : (D ^ n) (D' Ψ) = D' ((D ^ n) Ψ) := congrArg (fun T : V →L[ℂ] V => T Ψ) c
    have l : (D ^ (n + 1)) Ψ = (D ^ n) (D Ψ) := by rw [pow_succ]; rfl
    have r : (D' ^ (n + 1)) Ψ = D' ((D' ^ n) Ψ) := by rw [pow_succ']; rfl
    rw [l, r, h, map_smul, c', ih, map_smul, smul_smul, pow_succ']

/-- The premise of `powers` can be met with any rate, also one that is not a ratio of whole numbers. -/
theorem powers_met (D' : V →L[ℂ] V) (Ψ : V) (ρ : ℂ) : (ρ • D') * D' = D' * (ρ • D') ∧ (ρ • D') Ψ = ρ • D' Ψ := ⟨by rw [smul_mul_assoc, mul_smul_comm], rfl⟩

/-- **The zero point.** `X A e` is the reading of clock `A` that is recorded at the event `e`. The readings of `A` are those of `B` times `ρ` plus a fixed number `z`, at all events, exactly if the durations between all events are proportional and the readings differ by a number at one event `e₀`. So durations fix the rate, and one event fixes the zero point, if the clocks have one. -/
theorem zero_point {Ev : Type*} (X X' : Ev → V →L[ℂ] V) (Ψ : V) (ρ : ℂ) (e₀ : Ev) :
    (∃ z : ℂ, ∀ e, X e Ψ = ρ • X' e Ψ + z • Ψ) ↔ (∀ e f, (X e - X f) Ψ = ρ • (X' e - X' f) Ψ) ∧ ∃ z : ℂ, X e₀ Ψ = ρ • X' e₀ Ψ + z • Ψ := by
  constructor
  · rintro ⟨z, h⟩
    refine ⟨fun e f => ?_, z, h e₀⟩
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, h e, h f, smul_sub]; abel
  · rintro ⟨h, z, hz⟩
    refine ⟨z, fun e => ?_⟩
    have := h e e₀
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, smul_sub, sub_eq_iff_eq_add] at this
    rw [this, hz]; abel

#print axioms fit
#print axioms scatter_eq
#print axioms scatter_nonneg
#print axioms best
#print axioms rate_unique
#print axioms common
#print axioms unique
#print axioms must
#print axioms two
#print axioms spread
#print axioms rate_real
#print axioms powers
#print axioms powers_met
#print axioms zero_point
end Elapsed
