import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- The size of the universe as a quantum clock. The constraint for the size s
   and the energy E of everything else is  f'' = -E f  for the part of the
   state with the energy E, in units in which the constant is one. -/
namespace Grow
open Filter Topology Complex

/-- How the part with the energy E depends on the size: a phase if E is
    positive, a loss if E is negative. -/
noncomputable def rate (E : ℝ) : ℂ := (Real.sqrt (-E) : ℂ) + I * (Real.sqrt E : ℂ)

theorem rate_sq (E : ℝ) : rate E * rate E = -(E : ℂ) := by
  have h : ((Real.sqrt (-E) * Real.sqrt E : ℝ) : ℂ) = 0 := by
    rcases le_total 0 E with e | e
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : -E ≤ 0), zero_mul, ofReal_zero]
    · rw [Real.sqrt_eq_zero_of_nonpos e, mul_zero, ofReal_zero]
  have s : ((Real.sqrt (-E) * Real.sqrt (-E) - Real.sqrt E * Real.sqrt E : ℝ) : ℂ) = -(E : ℂ) := by
    rcases le_total 0 E with e | e
    · rw [Real.sqrt_eq_zero_of_nonpos (by linarith : -E ≤ 0), Real.mul_self_sqrt e]; push_cast; ring
    · rw [Real.sqrt_eq_zero_of_nonpos e, Real.mul_self_sqrt (by linarith)]; push_cast; ring
  unfold rate
  push_cast at h s
  linear_combination s + 2 * I * h + (Real.sqrt E : ℂ) * Real.sqrt E * I_sq

/-- The part of the state with the energy E in a universe that grows. -/
noncomputable def wave (E s : ℝ) : ℂ := exp (-(rate E * s))

theorem step (c d : ℂ) (s : ℝ) : HasDerivAt (fun s : ℝ => c * exp (d * s)) (c * (d * exp (d * s))) s := by
  have h : HasDerivAt (fun s : ℝ => d * (s : ℂ)) d s := by simpa using (ofRealCLM.hasDerivAt (x := s)).const_mul d
  simpa [mul_comm] using (h.cexp).const_mul c

/-- It obeys the constraint. -/
theorem obeys (E : ℝ) : (∀ s, HasDerivAt (wave E) (-rate E * wave E s) s) ∧
    ∀ s, HasDerivAt (fun s => -rate E * wave E s) (-(E : ℂ) * wave E s) s := by
  have h : ∀ s, HasDerivAt (wave E) (-rate E * wave E s) s := fun s => by
    have := step 1 (-rate E) s
    simpa [wave] using this
  refine ⟨h, fun s => ?_⟩
  have := (h s).const_mul (-rate E)
  rwa [show -rate E * (-rate E * wave E s) = -(E : ℂ) * wave E s by linear_combination wave E s * rate_sq E] at this

/-- Every solution for an energy that is not zero has a growing and a
    contracting part. -/
theorem every {E : ℝ} (hE : E ≠ 0) {f f' : ℝ → ℂ} (h1 : ∀ s, HasDerivAt f (f' s) s) (h2 : ∀ s, HasDerivAt f' (-(E : ℂ) * f s) s) :
    ∃ a b : ℂ, ∀ s : ℝ, f s = a * exp (-(rate E * s)) + b * exp (rate E * s) := by
  have r0 : rate E ≠ 0 := fun h => by
    have := rate_sq E
    rw [h, mul_zero, eq_comm, neg_eq_zero, ofReal_eq_zero] at this; exact hE this
  -- two combinations are constant
  have con : ∀ d : ℂ, d * d = -(E : ℂ) → ∃ c : ℂ, ∀ s : ℝ, f' s + d * f s = c * exp (d * s) := fun d hd => by
    have k : ∀ s, HasDerivAt (fun s : ℝ => (f' s + d * f s) * exp (-d * s)) 0 s := fun s => by
      have e := step 1 (-d) s
      simp only [one_mul] at e
      have := ((h2 s).add ((h1 s).const_mul d)).mul e
      convert this using 1
      simp only [Pi.add_apply]
      linear_combination (f s * exp (-d * s)) * hd
    have c := is_const_of_deriv_eq_zero (fun s => (k s).differentiableAt) fun s => (k s).deriv
    refine ⟨f' 0 + d * f 0, fun s => ?_⟩
    have := c s 0
    simp only [ofReal_zero, mul_zero, exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← exp_add]; simp
  obtain ⟨c, hc⟩ := con (rate E) (rate_sq E)
  obtain ⟨c', hc'⟩ := con (-rate E) (by rw [neg_mul_neg]; exact rate_sq E)
  refine ⟨-c' / (2 * rate E), c / (2 * rate E), fun s => ?_⟩
  have e1 := hc s
  have e2 := hc' s
  rw [neg_mul (rate E) (s : ℂ)] at e2
  field_simp
  linear_combination e1 - e2

/-- The size of a part. It stays the same if its energy is not negative. -/
theorem norm_wave (E s : ℝ) : ‖wave E s‖ = Real.exp (-(Real.sqrt (-E) * s)) := by
  rw [wave, Complex.norm_exp]; congr 1
  simp [rate]

/-- **A negative energy leaves no waves.** If a part with a negative energy
    stays bounded in a large universe, it dies out. -/
theorem dies {E : ℝ} (hE : E < 0) {f f' : ℝ → ℂ} (h1 : ∀ s, HasDerivAt f (f' s) s) (h2 : ∀ s, HasDerivAt f' (-(E : ℂ) * f s) s)
    {c : ℝ} (hc : ∀ s, 0 ≤ s → ‖f s‖ ≤ c) : ∃ a : ℂ, ∀ s, f s = a * wave E s := by
  obtain ⟨a, b, h⟩ := every hE.ne h1 h2
  have hr : rate E = ((Real.sqrt (-E) : ℝ) : ℂ) := by simp [rate, Real.sqrt_eq_zero_of_nonpos hE.le]
  have k0 : 0 < Real.sqrt (-E) := Real.sqrt_pos.mpr (by linarith)
  have b0 : b = 0 := by
    by_contra nb
    have big : Tendsto (fun s : ℝ => ‖b‖ * Real.exp (Real.sqrt (-E) * s)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop k0)).const_mul_atTop (norm_pos_iff.mpr nb)
    obtain ⟨s, hs, s0⟩ := ((big.eventually_gt_atTop (c + ‖a‖)).and (eventually_ge_atTop 0)).exists
    have n1 : ‖b * exp (rate E * s)‖ = ‖b‖ * Real.exp (Real.sqrt (-E) * s) := by
      rw [norm_mul, hr, ← ofReal_mul, ← ofReal_exp, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have n2 : ‖a * exp (-(rate E * s))‖ ≤ ‖a‖ := by
      rw [norm_mul, show ‖exp (-(rate E * s))‖ = _ from norm_wave E s]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    have e : b * exp (rate E * s) = f s - a * exp (-(rate E * s)) := by rw [h s]; ring
    have := norm_sub_le (f s) (a * exp (-(rate E * s)))
    rw [← e, n1] at this
    linarith [hc s s0]
  exact ⟨a, fun s => by rw [h s, b0, zero_mul, add_zero, wave]⟩

/-! ## The pair and other matter -/

/-- The amplitudes of the two parts of the pair, from the part a with the
    energy M + m and the part b with the energy M - m. -/
noncomputable def first (M m : ℝ) (a b : ℂ) (s : ℝ) : ℂ := 1 / 2 * (a * wave (M + m) s + b * wave (M - m) s)
noncomputable def second (M m : ℝ) (a b : ℂ) (s : ℝ) : ℂ := -I / 2 * (a * wave (M + m) s - b * wave (M - m) s)

/-- **The constraint for the pair, other matter of mass M and the size of the
    universe.** The pair has the energy that it has in the constraint of
    Dirac: it takes the two parts to m times each other. -/
theorem constraint (M m : ℝ) (a b : ℂ) : ∃ f' g' : ℝ → ℂ,
    (∀ s, HasDerivAt (first M m a b) (f' s) s) ∧ (∀ s, HasDerivAt (second M m a b) (g' s) s) ∧
    (∀ s, HasDerivAt f' (-(M * first M m a b s + m * (I * second M m a b s))) s) ∧
    ∀ s, HasDerivAt g' (-(M * second M m a b s - m * (I * first M m a b s))) s := by
  obtain ⟨p1, p2⟩ := obeys (M + m)
  obtain ⟨q1, q2⟩ := obeys (M - m)
  refine ⟨fun s => 1 / 2 * (a * (-rate (M + m) * wave (M + m) s) + b * (-rate (M - m) * wave (M - m) s)),
    fun s => -I / 2 * (a * (-rate (M + m) * wave (M + m) s) - b * (-rate (M - m) * wave (M - m) s)), fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · exact (((p1 s).const_mul a).add ((q1 s).const_mul b)).const_mul _
  · exact (((p1 s).const_mul a).sub ((q1 s).const_mul b)).const_mul _
  · convert (((p2 s).const_mul a).add ((q2 s).const_mul b)).const_mul (1 / 2 : ℂ) using 1
    unfold first second; push_cast
    linear_combination (1 / 2 * m * (a * wave (M + m) s - b * wave (M - m) s)) * I_sq
  · convert (((p2 s).const_mul a).sub ((q2 s).const_mul b)).const_mul (-I / 2 : ℂ) using 1
    unfold first second; push_cast
    ring

/-- The share of the first part. -/
noncomputable def share (M m : ℝ) (a b : ℂ) (s : ℝ) : ℝ :=
  normSq (first M m a b s) / (normSq (first M m a b s) + normSq (second M m a b s))

/-- The share depends on the ratio of the two parts of the state. -/
noncomputable def mix (q : ℂ) : ℝ := 1 / 2 + q.re / (1 + normSq q)

theorem share_mix (M m : ℝ) {a : ℂ} (ha : a ≠ 0) (b : ℂ) (s : ℝ) :
    share M m a b s = mix (b / a * exp ((rate (M + m) - rate (M - m)) * s)) := by
  have w0 : a * wave (M + m) s ≠ 0 := mul_ne_zero ha (exp_ne_zero _)
  let q : ℂ := b / a * exp ((rate (M + m) - rate (M - m)) * s)
  have hq : b * wave (M - m) s = a * wave (M + m) s * q := by
    have : wave (M - m) s = wave (M + m) s * exp ((rate (M + m) - rate (M - m)) * s) := by
      unfold wave; rw [← exp_add]; congr 1; ring
    simp only [q, this]; field_simp
  have n0 : normSq (a * wave (M + m) s) ≠ 0 := by rwa [Ne, normSq_eq_zero]
  have q0 : 1 + normSq q ≠ 0 := by have := normSq_nonneg q; linarith
  have h1 : normSq (1 / 2 : ℂ) = 1 / 4 := by norm_num [normSq_apply]
  have h2 : normSq (-I / 2 : ℂ) = 1 / 4 := by rw [normSq_div, normSq_neg, normSq_I]; norm_num [normSq_apply]
  have e1 : normSq (first M m a b s) = 1 / 4 * normSq (a * wave (M + m) s) * normSq (1 + q) := by
    rw [first, hq, show a * wave (M + m) s + a * wave (M + m) s * q = a * wave (M + m) s * (1 + q) by ring, normSq_mul, normSq_mul, h1]
    ring
  have e2 : normSq (second M m a b s) = 1 / 4 * normSq (a * wave (M + m) s) * normSq (1 - q) := by
    rw [second, hq, show a * wave (M + m) s - a * wave (M + m) s * q = a * wave (M + m) s * (1 - q) by ring, normSq_mul, normSq_mul, h2]
    ring
  have e3 : normSq (1 + q) + normSq (1 - q) = 2 * (1 + normSq q) := by simp [normSq_apply]; ring
  have e4 : normSq (1 + q) = 1 + normSq q + 2 * q.re := by simp [normSq_apply]; ring
  show _ = mix q
  rw [share, e1, e2, ← mul_add, e3, e4, mix]
  field_simp

/-- **When time goes on for the pair.** Take any state in which both energies
    occur. As the universe grows, the share of the first part settles exactly
    if the other matter weighs less than the pair. A pair alone settles. -/
theorem goes_on {M m : ℝ} (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∃ L, Tendsto (share M m a b) atTop (𝓝 L)) ↔ M < m := by
  rw [show share M m a b = fun s : ℝ => mix (b / a * exp ((rate (M + m) - rate (M - m)) * s)) from funext (share_mix M m ha b)]
  have c0 : b / a ≠ 0 := div_ne_zero hb ha
  constructor
  · rintro ⟨L, hL⟩
    by_contra no
    push_neg at no
    let δ : ℝ := Real.sqrt (M + m) - Real.sqrt (M - m)
    have δ0 : 0 < δ := sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
    have hr : rate (M + m) - rate (M - m) = I * (δ : ℂ) := by
      simp only [rate, δ, Real.sqrt_eq_zero_of_nonpos (by linarith : -(M + m) ≤ 0), Real.sqrt_eq_zero_of_nonpos (by linarith : -(M - m) ≤ 0)]
      push_cast; ring
    let q : ℝ → ℂ := fun s => b / a * exp ((rate (M + m) - rate (M - m)) * s)
    have nq : ∀ s, normSq (q s) = normSq (b / a) := fun s => by
      simp only [q, hr]
      rw [normSq_mul, show I * (δ : ℂ) * s = ((δ * s : ℝ) : ℂ) * I by push_cast; ring, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I]
      ring
    -- a quarter of a turn later the real part has become the imaginary part
    have quarter : ∀ s, q (s + Real.pi / 2 / δ) = I * q s := fun s => by
      simp only [q, hr]
      have : I * (δ : ℂ) * ((s + Real.pi / 2 / δ : ℝ) : ℂ) = I * δ * s + Real.pi / 2 * I := by
        have : (δ : ℂ) ≠ 0 := ofReal_ne_zero.mpr δ0.ne'
        push_cast; field_simp
      rw [this, exp_add, exp_pi_div_two_mul_I]; ring
    have two : ∀ s, (mix (q s) - 1 / 2) ^ 2 + (mix (q (s + Real.pi / 2 / δ)) - 1 / 2) ^ 2 = normSq (b / a) / (1 + normSq (b / a)) ^ 2 := fun s => by
      have p : 1 + normSq (b / a) ≠ 0 := by have := normSq_nonneg (b / a); linarith
      have n : (q s).re ^ 2 + (q s).im ^ 2 = normSq (b / a) := by rw [← nq s, normSq_apply]; ring
      simp only [mix, nq]
      rw [quarter]
      simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
      rw [← n]; rw [← n] at p; field_simp; ring
    have l2 : Tendsto (fun s => mix (q (s + Real.pi / 2 / δ))) atTop (𝓝 L) := hL.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have lim := ((hL.sub_const (1 / 2)).pow 2).add ((l2.sub_const (1 / 2)).pow 2)
    have con : (L - 1 / 2) ^ 2 + (L - 1 / 2) ^ 2 = normSq (b / a) / (1 + normSq (b / a)) ^ 2 :=
      tendsto_nhds_unique (lim.congr two) tendsto_const_nhds
    -- half a turn later the share is on the other side of one half
    have half : ∀ s, mix (q (s + Real.pi / 2 / δ + Real.pi / 2 / δ)) = 1 - mix (q s) := fun s => by
      rw [quarter, quarter]
      have : I * (I * q s) = -q s := by linear_combination q s * I_sq
      rw [this]; simp only [mix, normSq_neg, neg_re]; ring
    have l3 : Tendsto (fun s => mix (q (s + Real.pi / 2 / δ + Real.pi / 2 / δ))) atTop (𝓝 L) :=
      l2.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have : L = 1 - L := tendsto_nhds_unique (l3.congr half) (hL.const_sub 1)
    have pos : 0 < normSq (b / a) / (1 + normSq (b / a)) ^ 2 := by
      have := normSq_pos.mpr c0; positivity
    rw [← con, show L = 1 / 2 by linarith] at pos
    norm_num at pos
  · intro h
    refine ⟨1 / 2, ?_⟩
    have k : Real.sqrt (-(M + m)) - Real.sqrt (-(M - m)) < 0 := sub_neg.mpr (Real.sqrt_lt_sqrt_iff_of_pos (by linarith) |>.mpr (by linarith))
    have z : Tendsto (fun s : ℝ => b / a * exp ((rate (M + m) - rate (M - m)) * s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have e : ∀ s : ℝ, ‖b / a * exp ((rate (M + m) - rate (M - m)) * s)‖ =
          ‖b / a‖ * Real.exp ((Real.sqrt (-(M + m)) - Real.sqrt (-(M - m))) * s) := fun s => by
        rw [norm_mul, Complex.norm_exp]; congr 2
        simp [rate]
      simp only [e]
      have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg k)).const_mul ‖b / a‖
      simpa using this
    have cont : ContinuousAt mix 0 := by
      unfold mix
      refine continuousAt_const.add (continuous_re.continuousAt.div (continuousAt_const.add continuous_normSq.continuousAt) ?_)
      simp
    have := cont.tendsto.comp z
    rwa [show mix 0 = 1 / 2 by simp [mix]] at this

/-- **How the share changes if time goes on.** It swings at the rate
    √(M + m) - √(M - m) for each unit of the size. -/
theorem swings {M m : ℝ} (hm : 0 ≤ m) (h : m ≤ M) {a : ℂ} (ha : a ≠ 0) (b : ℂ) (s : ℝ) :
    share M m a b s = 1 / 2 + (b / a * exp (((Real.sqrt (M + m) - Real.sqrt (M - m)) * s : ℝ) * I)).re / (1 + normSq (b / a)) := by
  have hr : rate (M + m) - rate (M - m) = I * ((Real.sqrt (M + m) - Real.sqrt (M - m) : ℝ) : ℂ) := by
    simp only [rate, Real.sqrt_eq_zero_of_nonpos (by linarith : -(M + m) ≤ 0), Real.sqrt_eq_zero_of_nonpos (by linarith : -(M - m) ≤ 0)]
    push_cast; ring
  have e : exp ((rate (M + m) - rate (M - m)) * s) = exp (((Real.sqrt (M + m) - Real.sqrt (M - m)) * s : ℝ) * I) := by
    rw [hr]; congr 1; push_cast; ring
  rw [share_mix M m ha b s, e, mix, normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I]
  ring_nf

/-- The energy of the pair in the state with the amplitudes f and g is the
    number that Einstein's equations use in `Alone.weigh`. -/
theorem mean (m : ℝ) (f g : ℂ) : I * m * (star f * g - f * star g) = ((m * (normSq (f + I * g) - normSq (f - I * g)) / 2 : ℝ) : ℂ) := by
  have e1 := mul_conj (f + I * g)
  have e2 := mul_conj (f - I * g)
  simp only [map_add, map_sub, map_mul, conj_I] at e1 e2
  push_cast
  rw [← e1, ← e2]
  simp only [star_def]; ring

/-! ## The time of the pair -/

/-- **The time that the pair sees.** The difference of the two phases is the
    difference of the energies times one time t for both, as for a pair with
    an outside clock. -/
theorem clock {E₁ E₂ : ℝ} (h₁ : 0 < E₁) (h₂ : 0 ≤ E₂) (s : ℝ) :
    (Real.sqrt E₁ - Real.sqrt E₂) * s = (E₁ - E₂) * (s / (Real.sqrt E₁ + Real.sqrt E₂)) := by
  have p : Real.sqrt E₁ + Real.sqrt E₂ ≠ 0 := by have := Real.sqrt_pos.mpr h₁; have := Real.sqrt_nonneg E₂; positivity
  have a := Real.mul_self_sqrt h₁.le
  have b := Real.mul_self_sqrt h₂
  field_simp
  linear_combination s * (a - b)

/-- **Its own energy makes the pair swing faster.** Without the energy of the
    pair in the constraint, the rate would be m / √M. The true rate is larger,
    by at most a factor √2, which is reached for M = m. -/
theorem faster {M m : ℝ} (hm : 0 < m) (h : m ≤ M) :
    m / Real.sqrt M < Real.sqrt (M + m) - Real.sqrt (M - m) ∧
      Real.sqrt (M + m) - Real.sqrt (M - m) ≤ Real.sqrt 2 * (m / Real.sqrt M) ∧
        (Real.sqrt (M + m) - Real.sqrt (M - m) = Real.sqrt 2 * (m / Real.sqrt M) ↔ M = m) := by
  have M0 : 0 < M := lt_of_lt_of_le hm h
  have r0 := Real.sqrt_pos.mpr M0
  have rr := Real.mul_self_sqrt M0.le
  let x := Real.sqrt (M + m)
  let y := Real.sqrt (M - m)
  have x0 : 0 < x := Real.sqrt_pos.mpr (by linarith)
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have xx : x * x = M + m := Real.mul_self_sqrt (by linarith)
  have yy : y * y = M - m := Real.mul_self_sqrt (by linarith)
  have xy : y < x := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have k : (x - y) * (x + y) = 2 * m := by linear_combination xx - yy
  have t0 := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
  have tt := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s1 : x + y < 2 * Real.sqrt M := by nlinarith [mul_pos (sub_pos.mpr xy) (sub_pos.mpr xy)]
  have s2 : Real.sqrt 2 * Real.sqrt M ≤ x + y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [mul_nonneg x0.le y0]
  have p : 0 < x + y := by linarith
  have q : 0 < x - y := by linarith
  have back : m / Real.sqrt M * Real.sqrt M = m := div_mul_cancel₀ _ r0.ne'
  -- the rate times √M, compared with m
  have low : m < (x - y) * Real.sqrt M := by nlinarith [mul_lt_mul_of_pos_left s1 q]
  have high : (x - y) * Real.sqrt M ≤ Real.sqrt 2 * m := by
    have := mul_le_mul_of_nonneg_left s2 q.le
    rw [k] at this
    nlinarith [mul_le_mul_of_nonneg_left this t0.le]
  refine ⟨(div_lt_iff₀ r0).mpr low, ?_, ?_⟩
  · rw [← mul_div_assoc]; exact (le_div_iff₀ r0).mpr high
  · rw [← mul_div_assoc, eq_div_iff r0.ne']
    constructor
    · intro e
      have e0 : (x - y) * Real.sqrt M = Real.sqrt 2 * m := e
      have e' : (x - y) * (Real.sqrt 2 * Real.sqrt M) = (x - y) * (x + y) := by
        rw [k]; linear_combination Real.sqrt 2 * e0 + m * tt
      have e2 := mul_left_cancel₀ q.ne' e'
      have e3 : x * y = 0 := by
        have : (Real.sqrt 2 * Real.sqrt M) * (Real.sqrt 2 * Real.sqrt M) = (x + y) * (x + y) := by rw [e2]
        have e4 : (Real.sqrt 2 * Real.sqrt M) * (Real.sqrt 2 * Real.sqrt M) = 2 * M := by linear_combination (Real.sqrt M * Real.sqrt M) * tt + 2 * rr
        linarith
      have y1 : y = 0 := (mul_eq_zero.mp e3).resolve_left x0.ne'
      rw [y1] at yy; linarith
    · intro e
      have y1 : y = 0 := by show Real.sqrt (M - m) = 0; rw [e, sub_self, Real.sqrt_zero]
      have x1 : x = Real.sqrt 2 * Real.sqrt M := by
        show Real.sqrt (M + m) = _
        rw [← Real.sqrt_mul (by norm_num), ← e]; congr 1; ring
      show (x - y) * Real.sqrt M = _
      rw [y1, x1, ← e]; linear_combination Real.sqrt 2 * rr

#print axioms rate_sq
#print axioms obeys
#print axioms every
#print axioms dies
#print axioms constraint
#print axioms share_mix
#print axioms goes_on
#print axioms swings
#print axioms mean
#print axioms clock
#print axioms faster
end Grow
