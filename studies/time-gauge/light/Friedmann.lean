import Swings
import Uneventful
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/- **A closed universe filled with light.** Its size `a` obeys the constraint of general relativity: the energy of the light and the energy of the size, which is negative, add up to zero. So the state of the universe never changes. In the time of the light (conformal time) the size is an oscillator, `(p ^ 2 + a ^ 2) / 2`, for `a > 0`. Its levels are `2 m + 3 / 2`, and the matrix of `a ^ 2` between the levels is the one of the textbooks. Here it is shown that in the histories of such a universe the size follows Friedmann's law for a universe filled with light, and that a wave of the light tells how long ago the big bang was. -/
namespace Friedmann
open scoped InnerProductSpace ComplexConjugate
open Overall OneTime Within Unfolds Matched Allwaves Inlight Atomlight Swings Stored Waveclocks Overtones Travels Anyroom ContinuousLinearMap MeasureTheory
open Histories hiding push
open Accord hiding only

variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

section parts
/-- The amplitude for `u` in the rest of the universe, for each pattern of quanta. -/
noncomputable def part (u : W) : Field κ W →L[ℂ] Field κ ℂ := (innerSL ℂ u).compLpL 2 Measure.count

omit [Countable κ] in
theorem part_at (u : W) (v : Field κ W) (n : κ →₀ ℕ) : part u v n = ⟪u, v n⟫_ℂ := Measure.ae_count_iff.mp ((innerSL ℂ u).coeFn_compLpL v) n

/-- The operator that turns `u` into `u'`. -/
noncomputable def step (u u' : W) : W →L[ℂ] W := (innerSL ℂ u).smulRight u'

omit [Countable κ] in
theorem step_at (u u' x : W) : step u u' x = ⟪u, x⟫_ℂ • u' := by rw [step, ContinuousLinearMap.smulRight_apply, innerSL_apply]

omit [Countable κ] in
/-- What the step from `u` to `u'` shows is the overlap of the two amplitudes. -/
theorem crossing (u u' : W) (v v' : Field κ W) : ⟪v, beside (κ := κ) (step u u') v'⟫_ℂ = ⟪part u' v, part u v'⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
  show ⟪v n, beside (κ := κ) (step u u') v' n⟫_ℂ = ⟪part u' v n, part u v' n⟫_ℂ
  rw [beside_at, step_at, inner_smul_right, part_at, part_at, RCLike.inner_apply, inner_conj_symm]
end parts

/-- **The levels of the size.** `G m` is the state of the size with the energy `-(2 m + r)`. The energy of the size is negative, so its phase turns the other way round than the one of the light. The number `r` contains the lowest energies of the size and of the light. -/
structure Sizes (R : ℝ → W ≃ₗᵢ[ℂ] W) (G : ℕ → W) (r : ℝ) : Prop where
  apart : Orthonormal ℂ G
  turns : ∀ m t, R t (G m) = turn ((2 * m + r) * t) • G m

/-- The number in the matrix of `a ^ 2` between the levels `m` and `m + 1`. -/
noncomputable def link (m : ℕ) : ℝ := √((2 * m + 2) * (2 * m + 3)) / 2

/-- The part of `a ^ 2` that goes one level up. Levels above `M` are left out. -/
noncomputable def grow (G : ℕ → W) (M : ℕ) : W →L[ℂ] W := ∑ m ∈ Finset.range M, (link m : ℂ) • step (G m) (G (m + 1))

/-- The part of `a ^ 2` that stays in each level. It is the energy of the size with the other sign. -/
noncomputable def stay (G : ℕ → W) (M : ℕ) : W →L[ℂ] W := ∑ m ∈ Finset.range (M + 1), ((2 * m + 3 / 2 : ℝ) : ℂ) • step (G m) (G m)

variable {R : ℝ → W ≃ₗᵢ[ℂ] W} {G : ℕ → W} {r : ℝ} {f : κ → ℝ}

omit [Countable κ] in
theorem Sizes.sees (h : Sizes R G r) (m : ℕ) (t : ℝ) (x : W) : ⟪G m, R t x⟫_ℂ = turn ((2 * m + r) * t) * ⟪G m, x⟫_ℂ := by
  have e : ⟪R t (G m), R t x⟫_ℂ = ⟪G m, x⟫_ℂ := (R t).inner_map_map _ _
  rw [h.turns, inner_smul_left] at e
  rw [← e, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, turn_norm]
  simp

omit [Countable κ] in
theorem Sizes.grow_ticks (h : Sizes R G r) (M : ℕ) (t : ℝ) (x : W) : grow G M (R t x) = turn (-2 * t) • R t (grow G M x) := by
  rw [grow, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, step_at, step_at, h.sees, map_smul, map_smul, h.turns, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have e : turn ((2 * m + r) * t) = turn (-2 * t) * turn ((2 * (m + 1 : ℕ) + r) * t) := by
    rw [← turn_add]
    congr 1
    push_cast
    ring
  rw [e]
  ring

omit [Countable κ] in
theorem Sizes.stay_ticks (h : Sizes R G r) (M : ℕ) (t : ℝ) (x : W) : stay G M (R t x) = R t (stay G M x) := by
  rw [stay, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, step_at, step_at, h.sees, map_smul, map_smul, h.turns, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

variable [CompleteSpace W]

/-- **The square of the size**, for the levels up to `M`. -/
noncomputable def square (G : ℕ → W) (M : ℕ) : W →L[ℂ] W := stay G M + (grow G M + adjoint (grow G M))

/-- What a quantity of the size shows in the state `v` of the universe. -/
noncomputable def mean (A : W →L[ℂ] W) (v : Field κ W) : ℂ := ⟪v, beside (κ := κ) A v⟫_ℂ

omit [CompleteSpace W] in
theorem later (A : W →L[ℂ] W) (c : ℂ) (t : ℝ) (h : ∀ x, A (R t x) = c • R t (A x)) (v : Field κ W) : mean A (law f R t v) = c * mean A v := by
  have e : beside (κ := κ) A (law f R t v) = c • law f R t (beside A v) := same fun n => by
    rw [beside_at, law, swing_at, at_smul, swing_at, beside_at, map_smul, h, smul_comm]
  rw [mean, e, inner_smul_right, LinearIsometryEquiv.inner_map_map, mean]

omit [Countable κ] in
theorem mean_square (M : ℕ) (v : Field κ W) : mean (square G M) v = mean (stay G M) v + ((2 * (mean (grow G M) v).re : ℝ) : ℂ) := by
  have a : beside (κ := κ) (adjoint (grow G M)) = adjoint (beside (grow G M)) := (beside_star _).symm
  rw [mean, square, beside_add, beside_add, a, ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, inner_add_right, inner_add_right, adjoint_inner_right, ← inner_conj_symm (beside (κ := κ) (grow G M) v) v, Complex.add_conj]
  rfl

omit [Countable κ] [CompleteSpace W] in
theorem mean_stay (M : ℕ) (v : Field κ W) : mean (stay G M) v = ((∑ m ∈ Finset.range (M + 1), (2 * m + 3 / 2) * ‖part (G m) v‖ ^ 2 : ℝ) : ℂ) := by
  rw [mean, stay, beside_sum, ContinuousLinearMap.sum_apply, inner_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [beside_smul, ContinuousLinearMap.smul_apply, inner_smul_right, crossing, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

omit [Countable κ] [CompleteSpace W] in
theorem mean_grow (M : ℕ) (v : Field κ W) : mean (grow G M) v = ∑ m ∈ Finset.range M, (link m : ℂ) * ⟪part (G (m + 1)) v, part (G m) v⟫_ℂ := by
  rw [mean, grow, beside_sum, ContinuousLinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [beside_smul, ContinuousLinearMap.smul_apply, inner_smul_right, crossing]

/-- **Friedmann's law, exactly and in every state.** At the time `t` the mean of the squared size is a constant number and a swing with the period `π`. -/
theorem Sizes.follows (h : Sizes R G r) (M : ℕ) (v : Field κ W) (t : ℝ) : mean (square G M) (law f R t v) = mean (stay G M) v + ((2 * (turn (-2 * t) * mean (grow G M) v).re : ℝ) : ℂ) := by
  rw [mean_square, later (stay G M) 1 t (fun x => by rw [one_smul, h.stay_ticks]), one_mul, later (grow G M) _ t (h.grow_ticks M t)]

/-- **The same as an equation of motion.** The second derivative of the mean squared size `S` is `4 (E - S)`, where `E` is the energy that stands against the size. In a state that obeys the constraint this is the energy of the light, up to a constant number. The equation follows from Friedmann's equation for a closed universe with light, but it says less: a size that stands still at `E` obeys it as well. How much is missing is in `Populated.friedmann`. -/
theorem Sizes.moves (h : Sizes R G r) (M : ℕ) (v : Field κ W) : ∃ S' : ℝ → ℝ, (∀ t, HasDerivAt (fun t => (mean (square G M) (law f R t v)).re) (S' t) t) ∧ ∀ t, HasDerivAt S' (4 * ((mean (stay G M) v).re - (mean (square G M) (law f R t v)).re)) t := by
  set d := mean (grow G M) v
  have e : ∀ t, (mean (square G M) (law f R t v)).re = (mean (stay G M) v).re + 2 * (d.re * Real.cos (2 * t) + d.im * Real.sin (2 * t)) := fun t => by
    rw [h.follows, Complex.add_re, Complex.ofReal_re, Complex.mul_re]
    have c : (turn (-2 * t)).re = Real.cos (2 * t) := by rw [turn]; simp [Complex.exp_re]
    have s : (turn (-2 * t)).im = -Real.sin (2 * t) := by rw [turn]; simp [Complex.exp_im]
    rw [c, s]
    ring
  have two : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 2 * t) 2 t := fun t => by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  refine ⟨fun t => 4 * (d.im * Real.cos (2 * t) - d.re * Real.sin (2 * t)), fun t => ?_, fun t => ?_⟩
  · rw [funext e]
    exact (((((two t).cos.const_mul d.re).add ((two t).sin.const_mul d.im)).const_mul 2).const_add _).congr_deriv (by ring)
  · rw [e]
    exact ((((two t).cos.const_mul d.im).sub ((two t).sin.const_mul d.re)).const_mul 4).congr_deriv (by ring)

omit κ [Countable κ] W [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] in
/-- **Weak gravitational waves are waves of the same kind.** The size `a` of a closed universe with light obeys `a'' = -a`. A weak gravitational wave `h` in it obeys `a h'' + 2 a' h' + (n ^ 2 - 1) a h = 0`, with a whole number `n` from `3` on. Then the size times the wave swings evenly, with the frequency `n`, as a wave of light does. The growth of space does not disturb it. -/
theorem gravity_waves {a a' h h' h'' : ℝ → ℝ} {n : ℝ} (da : ∀ t, HasDerivAt a (a' t) t) (da' : ∀ t, HasDerivAt a' (-a t) t) (dh : ∀ t, HasDerivAt h (h' t) t) (dh' : ∀ t, HasDerivAt h' (h'' t) t) (wave : ∀ t, a t * h'' t + 2 * a' t * h' t + (n ^ 2 - 1) * (a t * h t) = 0) :
    ∃ v' : ℝ → ℝ, (∀ t, HasDerivAt (fun t => a t * h t) (v' t) t) ∧ ∀ t, HasDerivAt v' (-(n ^ 2) * (a t * h t)) t :=
  ⟨fun t => a' t * h t + a t * h' t, fun t => (da t).mul (dh t), fun t => (((da' t).mul (dh t)).add ((da t).mul (dh' t))).congr_deriv (by linarith [wave t])⟩

theorem link_le (m : ℕ) : link m ≤ m + 5 / 4 := by
  rw [link, div_le_iff₀ two_pos]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

theorem link_ge (m : ℕ) : (m : ℝ) + 1 ≤ link m := by
  rw [link, le_div_iff₀ two_pos]
  exact Real.le_sqrt_of_sq_le (by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

omit [Countable κ] [CompleteSpace W] in
/-- **The swing is never larger than the constant part**, so the mean squared size is never negative. -/
theorem swing_le (M : ℕ) (v : Field κ W) : 2 * ‖mean (grow G M) v‖ ≤ (mean (stay G M) v).re := by
  rw [mean_stay, mean_grow, Complex.ofReal_re]
  set q : ℕ → ℝ := fun m => ‖part (G m) v‖ ^ 2 with hq
  have each : ∀ m ∈ Finset.range M, ‖(link m : ℂ) * ⟪part (G (m + 1)) v, part (G m) v⟫_ℂ‖ ≤ (m + 5 / 4) * ((q (m + 1) + q m) / 2) := fun m _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [link_ge m, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
    refine mul_le_mul (link_le m) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (by positivity)
    simp only [hq]
    nlinarith [sq_nonneg (‖part (G (m + 1)) v‖ - ‖part (G m) v‖)]
  have all : ∀ M : ℕ, 2 * ∑ m ∈ Finset.range M, ((m : ℝ) + 5 / 4) * ((q (m + 1) + q m) / 2) + (M + 5 / 4) * q M ≤ ∑ m ∈ Finset.range (M + 1), (2 * (m : ℝ) + 3 / 2) * q m := fun M => by
    induction M with
    | zero =>
      have : 0 ≤ q 0 := sq_nonneg _
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, Finset.sum_range_one, Nat.cast_zero]
      linarith
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ _ (M + 1)]
      push_cast
      linarith
  have q0 : 0 ≤ q M := sq_nonneg _
  have := mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ each) (zero_le_two (α := ℝ))
  linarith [all M, mul_nonneg (by positivity : (0 : ℝ) ≤ M + 5 / 4) q0]

omit [Countable κ] in
theorem square_nonneg (M : ℕ) (v : Field κ W) : 0 ≤ (mean (square G M) v).re := by
  rw [mean_square, Complex.add_re, Complex.ofReal_re]
  linarith [swing_le (G := G) M v, neg_abs_le (mean (grow G M) v).re, Complex.abs_re_le_norm (mean (grow G M) v)]

section average
variable {J : Type*} [Fintype J]

/-- Numbers `q j` that are at most `E j` and whose average is nearly the one of `E j` are nearly equal to `E j`. -/
theorem near {E : J → ℝ} {q : J → ℂ} (le : ∀ j, ‖q j‖ ≤ E j) {F e : ℝ} (sum : ∑ j, E j = F) (short : F - e ≤ (∑ j, q j).re) : ∑ j, ‖(E j : ℂ) - q j‖ ≤ √(2 * F * e) := by
  have E0 : ∀ j, 0 ≤ E j := fun j => (norm_nonneg _).trans (le j)
  have re : ∀ j, 0 ≤ E j - (q j).re := fun j => by linarith [le j, Complex.re_le_norm (q j)]
  have each : ∀ j, ‖(E j : ℂ) - q j‖ ≤ √(2 * E j) * √(E j - (q j).re) := fun j => by
    rw [← Real.sqrt_mul (by linarith [E0 j])]
    refine Real.le_sqrt_of_sq_le ?_
    have n : ‖q j‖ ^ 2 = (q j).re * (q j).re + (q j).im * (q j).im := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have l := pow_le_pow_left₀ (norm_nonneg _) (le j) 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
    nlinarith
  refine (Finset.sum_le_sum fun j _ => each j).trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_)
  have s1 : ∑ j, √(2 * E j) ^ 2 = 2 * F := by
    rw [← sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (by linarith [E0 j])
  have s2 : ∑ j, √(E j - (q j).re) ^ 2 ≤ e := by
    rw [Finset.sum_congr rfl fun j _ => Real.sq_sqrt (re j), Finset.sum_sub_distrib, sum, ← Complex.re_sum]
    linarith
  have F0 : 0 ≤ F := by rw [← sum]; exact Finset.sum_nonneg fun j _ => E0 j
  rw [s1, Real.sqrt_mul (by linarith : (0 : ℝ) ≤ 2 * F)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt s2) (Real.sqrt_nonneg _)

end average

section state
open Swings
variable {k : κ} {n₀ : κ →₀ ℕ}

omit [Countable κ] [CompleteSpace W] in
theorem only_smul (n : κ →₀ ℕ) (c : ℂ) (w : W) : (only n (c • w) : Field κ W) = c • only n w := by
  classical
  refine same fun m => ?_
  rw [at_smul, only_at, only_at]
  split
  · rfl
  · rw [smul_zero]

omit [CompleteSpace W] in
theorem grow_level (h : Orthonormal ℂ G) {m C : ℕ} (hm : m < C) : grow G C (G m) = (link m : ℂ) • G (m + 1) := by
  rw [grow, ContinuousLinearMap.sum_apply, Finset.sum_eq_single m (fun j _ jm => ?_) fun e => absurd (Finset.mem_range.mpr hm) e]
  · rw [ContinuousLinearMap.smul_apply, step_at, inner_self_eq_norm_sq_to_K, h.1]
    simp
  · rw [ContinuousLinearMap.smul_apply, step_at, h.2 jm, zero_smul, smul_zero]

omit [CompleteSpace W] in
theorem stay_level (h : Orthonormal ℂ G) {m C : ℕ} (hm : m ≤ C) : stay G C (G m) = ((2 * m + 3 / 2 : ℝ) : ℂ) • G m := by
  rw [stay, ContinuousLinearMap.sum_apply, Finset.sum_eq_single m (fun j _ jm => ?_) fun e => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) e]
  · rw [ContinuousLinearMap.smul_apply, step_at, inner_self_eq_norm_sq_to_K, h.1]
    simp
  · rw [ContinuousLinearMap.smul_apply, step_at, h.2 jm, zero_smul, smul_zero]

/-- One term of the state: `i` more quanta in the wave `k`, and the size `i` levels higher. -/
noncomputable def term (G : ℕ → W) (k : κ) (n₀ : κ →₀ ℕ) (M i : ℕ) : Field κ W := only (n₀ + Finsupp.single k i) (G (M + i))

/-- **A universe with a beginning.** It is an even sum of `K` terms. In each of them light and size have the energies that belong together. -/
noncomputable def burst (G : ℕ → W) (k : κ) (n₀ : κ →₀ ℕ) (M K : ℕ) : Field κ W := ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, term G k n₀ M i

omit [Countable κ] in
theorem terms (h : Orthonormal ℂ G) (M : ℕ) : Orthonormal ℂ (term G k n₀ M) := by
  classical
  refine orthonormal_iff_ite.mpr fun i j => ?_
  rw [term, term, only_inner, only_at]
  by_cases ij : i = j
  · subst ij
    rw [if_pos rfl, if_pos rfl, inner_self_eq_norm_sq_to_K, h.1]
    simp
  · rw [if_neg ij, if_neg, inner_zero_right]
    intro e
    exact ij (Finsupp.single_injective k (add_left_cancel e))

omit [Countable κ] in
/-- A sum over the terms, seen from the state. -/
theorem burst_inner (h : Orthonormal ℂ G) (M K : ℕ) (c : ℕ → ℂ) (s : ℕ) : ⟪burst G k n₀ M K, ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, c i • term G k n₀ M (i + s)⟫_ℂ = (K : ℂ)⁻¹ * ∑ i ∈ Finset.range K, if i + s < K then c i else 0 := by
  have q : conj (((√K : ℝ) : ℂ)⁻¹) * ((√K : ℝ) : ℂ)⁻¹ = (K : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg K), Complex.ofReal_natCast]
  rw [burst, inner_smul_left, inner_smul_right, ← mul_assoc, q, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, sum_inner, Finset.sum_congr rfl fun j _ => orthonormal_iff_ite.mp (terms h M) j (i + s), Finset.sum_ite_eq']
  by_cases l : i + s < K
  · rw [if_pos (Finset.mem_range.mpr l), if_pos l, mul_one]
  · rw [if_neg fun e => l (Finset.mem_range.mp e), if_neg l, mul_zero]

omit [Countable κ] in
theorem burst_one (h : Orthonormal ℂ G) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) : ‖burst G k n₀ M K‖ = 1 := by
  have e := burst_inner (k := k) (n₀ := n₀) h M K (fun _ => 1) 0
  have a : ∑ i ∈ Finset.range K, (1 : ℂ) • term G k n₀ M (i + 0) = ∑ i ∈ Finset.range K, term G k n₀ M i := Finset.sum_congr rfl fun i _ => by rw [one_smul, add_zero]
  have b : ∑ i ∈ Finset.range K, (if i + 0 < K then (1 : ℂ) else 0) = K := by
    rw [Finset.sum_congr rfl fun i hi => if_pos (by rw [add_zero]; exact Finset.mem_range.mp hi), Finset.sum_const, Finset.card_range, nsmul_one]
  rw [a, b, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr K0)] at e
  have n : (‖burst G k n₀ M K‖ : ℂ) ^ 2 = 1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (burst G k n₀ M K)).symm.trans e
  have : ‖burst G k n₀ M K‖ ^ 2 = 1 := by exact_mod_cast n
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this

omit [CompleteSpace W] in
/-- **The state obeys the constraint**: the law of the universe does nothing to it. -/
theorem Sizes.burst_rests (h : Sizes R G r) (two : f k = 2) {M : ℕ} (fits : energy f n₀ = 2 * M + r) (K : ℕ) (t : ℝ) : law f R t (burst G k n₀ M K) = burst G k n₀ M K := by
  rw [burst, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term, law_only, h.turns, energy_add, energy_one, two, fits]
  rw [only_smul, smul_smul, ← turn_add]
  have z : -(2 * (M : ℝ) + r + i * 2) * t + (2 * ((M + i : ℕ) : ℝ) + r) * t = 0 := by push_cast; ring
  rw [add_comm] at z
  rw [z]
  simp [turn]

omit [Countable κ] in
/-- **The energy that stands against the size in the state**, which is the mean of the squared size. Because of the constraint it is the energy of the light, up to a constant number. -/
theorem burst_stay (h : Orthonormal ℂ G) {M K C : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) : mean (stay G C) (burst G k n₀ M K) = ((2 * M + K + 1 / 2 : ℝ) : ℂ) := by
  have e : beside (κ := κ) (stay G C) (burst G k n₀ M K) = ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, ((2 * ((M + i : ℕ) : ℝ) + 3 / 2 : ℝ) : ℂ) • term G k n₀ M (i + 0) := by
    rw [burst, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [term, beside_only, stay_level h (by have := Finset.mem_range.mp hi; omega), only_smul, term, add_zero]
  rw [mean, e, burst_inner h, Finset.sum_congr rfl fun i hi => if_pos (by rw [add_zero]; exact Finset.mem_range.mp hi), ← Complex.ofReal_sum]
  have s : ∀ K : ℕ, ∑ i ∈ Finset.range K, (2 * ((M + i : ℕ) : ℝ) + 3 / 2) = K * (2 * M + K + 1 / 2) := fun K => by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [s, Complex.ofReal_mul, Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr K0), one_mul]

/-- **How strongly the size is tied to the wave in this state**: nearly as strongly as possible. -/
theorem burst_tied (h : Orthonormal ℂ G) {M K C : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) : ∃ c : ℝ, ⟪burst G k n₀ M K, adjoint (hand (W := W) k) (beside (κ := κ) (grow G C) (burst G k n₀ M K))⟫_ℂ = c ∧ 2 * M + K + 1 / 2 - 2 * (2 * M + K + 1 / 2) / K ≤ 2 * c := by
  have e : adjoint (hand (W := W) k) (beside (κ := κ) (grow G C) (burst G k n₀ M K)) = ((√K : ℝ) : ℂ)⁻¹ • ∑ i ∈ Finset.range K, (link (M + i) : ℂ) • term G k n₀ M (i + 1) := by
    rw [burst, map_smul, map_smul, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [term, beside_only, grow_level h (by have := Finset.mem_range.mp hi; omega), only_smul, map_smul, hand_take, put_only, term, add_assoc, ← Finsupp.single_add, add_assoc]
  refine ⟨(K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, if i + 1 < K then link (M + i) else 0, ?_, ?_⟩
  · rw [e, burst_inner h]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero K0
    have low : ∀ N : ℕ, (N : ℝ) * (2 * M + N + 1) ≤ 2 * ∑ i ∈ Finset.range N, link (M + i) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have := link_ge (M + N)
        push_cast at this ⊢
        nlinarith
    have s : ∑ i ∈ Finset.range (N + 1), (if i + 1 < N + 1 then link (M + i) else 0) = ∑ i ∈ Finset.range N, link (M + i) := by
      rw [Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
      exact Finset.sum_congr rfl fun i hi => if_pos (by have := Finset.mem_range.mp hi; omega)
    rw [Nat.succ_eq_add_one, s]
    have p : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr N.succ_pos
    have l := low N
    have x : 2 * (((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range N, link (M + i)) = (2 * ∑ i ∈ Finset.range N, link (M + i)) / ((N + 1 : ℕ) : ℝ) := by rw [div_eq_inv_mul]; ring
    rw [x, sub_le_iff_le_add, ← add_div, le_div_iff₀ p]
    push_cast at l ⊢
    nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M), (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- The wave of the state is never empty. -/
theorem burst_full (h : Orthonormal ℂ G) (has : 1 ≤ n₀ k) (M : ℕ) {K : ℕ} (K0 : K ≠ 0) : ‖hand k (burst G k n₀ M K)‖ = 1 := by
  obtain ⟨n₁, rfl⟩ : ∃ n₁, n₀ = n₁ + Finsupp.single k 1 := ⟨n₀ - Finsupp.single k 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr has)).symm⟩
  have e : burst G k (n₁ + Finsupp.single k 1) M K = adjoint (hand (W := W) k) (burst G k n₁ M K) := by
    rw [burst, burst, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term, term, hand_take, put_only, add_right_comm]
  rw [e, ← ContinuousLinearMap.mul_apply, hand_full, ContinuousLinearMap.one_apply]
  exact burst_one h M K0

theorem law_alone (k : κ) : Evolves (law (W := W) f R) (law f R) fun _ => push hand (fun _ => beside (κ := κ) (0 : W →L[ℂ] W)) {k} := by
  have z : push hand (fun _ => beside (κ := κ) (0 : W →L[ℂ] W)) {k} = 0 := by
    have b : beside (κ := κ) (0 : W →L[ℂ] W) = 0 := ContinuousLinearMap.ext fun v => same fun n => by
      rw [beside_at, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply]
      exact (Measure.ae_count_iff.mp (Lp.coeFn_zero W 2 (Measure.count : Measure (κ →₀ ℕ))) n).symm
    rw [push, Finset.sum_singleton, b, zero_mul, map_zero, add_zero]
  rw [z]
  refine ⟨fun _ => map_zero _, fun _ => rfl, fun x t => ?_⟩
  have c : (fun t => (law f R t).symm (law f R t x)) = fun _ => x := funext fun t => (law f R t).symm_apply_apply x
  rw [c, ContinuousLinearMap.zero_apply, map_zero, smul_zero]
  exact hasDerivAt_const t x

/-- **Every universe of this kind has histories.** Space is closed. The universe contains light and has a size, and its state `Φ` obeys the constraint: the law does nothing to it. The wave `k` of the light has the frequency `2` and is never empty. Ask this wave for its position. Then `Φ` is a mixture of finitely many histories `χ j`. For everything about the size the mixture shows exactly what `Φ` shows. The wave goes on evenly from the position `w j`, up to `δ` in the mean square over the histories. The size follows the law of `Sizes.follows` in each history, as in every state. How far it swings is the mean of `grow`. On average over the histories this swing is as large as the tie between the size and the wave in `Φ`. If there is no such tie, the size need not swing. -/
theorem every [DecidableEq κ] (h : Sizes R G r) (two : f k = 2) {Φ : Field κ W} (one : ‖Φ‖ = 1) (rest : ∀ t, law f R t Φ = Φ) (never : ‖hand k Φ‖ = 1) (C : ℕ) {T : ℝ} (T0 : 0 ≤ T) {δ : ℝ} (d0 : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → ℂ), (∀ j, ‖w j‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧
      (∀ t, ∑ j, ‖hand k (law f R t (χ j)) - (w j * turn (-2 * t)) • law f R t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
      (∀ t, 0 ≤ t → t ≤ T → ∀ A : W →L[ℂ] W, ∑ j, mean A (law f R t (χ j)) = mean A Φ) ∧
      (∀ t : J → ℝ, ∑ j, mean (stay G C) (law f R (t j) (χ j)) = mean (stay G C) Φ) ∧
      ‖∑ j, conj (w j) * mean (grow G C) (χ j) - ⟪hand k Φ, beside (grow G C) Φ⟫_ℂ‖ ≤ δ := by
  set P := beside (κ := κ) (grow G C) with hP
  have p0 : 0 ≤ ‖P‖ := P.opNorm_nonneg
  -- how sharp the positions have to be
  set δ' := min δ (δ / (‖P‖ + 1)) with hδ'
  have δ0 : 0 < δ' := lt_min d0 (by positivity)
  have small : δ' * ‖P‖ ≤ δ := by
    have a : δ' * (‖P‖ + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  obtain ⟨J, i, χ, w, w1, sum, all⟩ := sure (fun _ => (0 : W →L[ℂ] W)) {k} (law_alone (f := f) (R := R) k) one (fun t => ⟨1, by rw [one_smul]; exact rest t⟩) (fun j hj => by rw [Finset.mem_singleton.mp hj]; exact never) T0 δ0
  have moves : ∀ t, ∀ v : Field κ W, hand k (law f R t v) = turn (-2 * t) • law f R t (hand k v) := fun t v => by
    have a := (waves f R).ticks k t (Set.mem_univ t) v
    rw [zero_mul] at a
    rw [sub_eq_zero.mp (norm_le_zero_iff.mp a), two]
  have goes : ∀ t, ∑ j, ‖hand k (law f R t (χ j)) - (w j k * turn (-2 * t)) • law f R t (χ j)‖ ^ 2 = ∑ j, ‖hand k (χ j) - w j k • χ j‖ ^ 2 := fun t => Finset.sum_congr rfl fun j _ => by
    rw [moves, mul_comm (w j k), mul_smul, ← smul_sub, ← map_smul (law f R t), ← map_sub, norm_smul, turn_norm, one_mul, LinearIsometryEquiv.norm_map]
  obtain ⟨sharp0, means0, -⟩ := all 0 le_rfl T0
  have start := sharp0 k (Finset.mem_singleton_self k)
  rw [two, goes 0] at start
  have com : ∀ A : W →L[ℂ] W, ∀ i ∈ ({k} : Finset κ), beside (κ := κ) A * adjoint (hand (W := W) i) = adjoint (hand (W := W) i) * beside A := fun A i _ => by
    rw [hand_take]
    exact (beside_put _ _).eq
  have shows : ∀ t, 0 ≤ t → t ≤ T → ∀ A : W →L[ℂ] W, ∑ j, mean A (law f R t (χ j)) = mean A Φ := fun t t0 tT A => (all t t0 tT).2.1 _ (com A)
  have stays : ∀ j t, mean (stay G C) (law f R t (χ j)) = mean (stay G C) (χ j) := fun j t => by
    rw [later (stay G C) 1 t (fun x => by rw [one_smul, h.stay_ticks]), one_mul]
  refine ⟨J, i, χ, fun j => w j k, fun j => w1 j k, sum, fun t => ?_, shows, fun t => ?_, ?_⟩
  · rw [goes]
    exact start.trans (pow_le_pow_left₀ δ0.le (min_le_left _ _) 2)
  · rw [← shows 0 le_rfl T0 (stay G C)]
    exact Finset.sum_congr rfl fun j _ => by rw [stays, stays]
  -- the tie between the size and the wave
  have con := means0 (adjoint (hand (W := W) k) * P) fun i hi => by
    rw [Finset.mem_singleton.mp hi, mul_assoc, com (grow G C) k (Finset.mem_singleton_self k), ← mul_assoc]
  simp only [ContinuousLinearMap.mul_apply] at con
  have con' : ∑ j, ⟪χ j, adjoint (hand (W := W) k) (P (χ j))⟫_ℂ = ⟪hand k Φ, P Φ⟫_ℂ := by
    rw [← adjoint_inner_right (hand (W := W) k), ← con]
    refine Finset.sum_congr rfl fun j _ => ?_
    have g : P (law f R 0 (χ j)) = law f R 0 (P (χ j)) := same fun n => by
      rw [hP, beside_at, law, swing_at, swing_at, beside_at, map_smul, h.grow_ticks]
      simp [turn]
    rw [g, adjoint_inner_right, adjoint_inner_right, moves, inner_smul_left, LinearIsometryEquiv.inner_map_map]
    simp [turn]
  have ties := tied (V := Field κ W) (b := hand k) (P := P) (p := ‖P‖) sum δ0.le le_rfl start (by rw [con', sub_self, norm_zero])
  rw [add_zero] at ties
  exact ties.trans small

/-- **A universe that never changes has histories with a big bang.** Space is closed and filled with light. The wave `k` is a lowest wave of the light, with the frequency `2`. Any other waves may contain quanta as well: `n₀` is any pattern in which the wave `k` is not empty. The state `burst` obeys the constraint (`Sizes.burst_rests`): the law does nothing to it, and its size does not change. It is a mixture of finitely many histories `χ j`. For everything about the size the mixture shows exactly what the state shows. The wave `k` goes on evenly from the position `w j`, up to `δ` in the mean square over the histories. And the size follows Friedmann's law: at the time `t` the mean of its square is `E (1 + c)`, where `E` is the energy that stands against the size in this history and `c` is the real part of the position of the wave at this time. So the squared size swings between nearly zero and `2 E`, and the wave shows when it was nearly zero. The error is at most `2 / √K + δ`, as a share of `E`, in the average over the histories. Each history may be looked at at its own time `t j`. -/
theorem big_bang [DecidableEq κ] (h : Sizes R G r) (two : f k = 2) (has : 1 ≤ n₀ k) {M K C : ℕ} (K0 : K ≠ 0) (cap : M + K ≤ C) (fits : energy f n₀ = 2 * M + r) {T : ℝ} (T0 : 0 ≤ T) {δ : ℝ} (d0 : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (χ : J → Field κ W) (w : J → ℂ), (∀ j, ‖w j‖ = 1) ∧ ∑ j, ‖χ j‖ ^ 2 = 1 ∧
      (∀ t, ∑ j, ‖hand k (law f R t (χ j)) - (w j * turn (-2 * t)) • law f R t (χ j)‖ ^ 2 ≤ δ ^ 2) ∧
      (∀ t, 0 ≤ t → t ≤ T → ∀ A : W →L[ℂ] W, ∑ j, mean A (law f R t (χ j)) = mean A (burst G k n₀ M K)) ∧
      ∑ j, (mean (stay G C) (χ j)).re = 2 * M + K + 1 / 2 ∧
      ∀ t : J → ℝ, ∑ j, |(mean (square G C) (law f R (t j) (χ j))).re - (mean (stay G C) (χ j)).re * (1 + (w j * turn (-2 * t j)).re)| ≤ (2 / √K + δ) * (2 * M + K + 1 / 2) := by
  set E : ℝ := 2 * M + K + 1 / 2 with hE
  have E0 : 0 < E := by positivity
  have Kp : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero K0)
  set δ' := min δ (δ ^ 2 * E / 4) with hδ'
  have δ0 : 0 < δ' := lt_min d0 (by positivity)
  have small : 4 * δ' ≤ δ ^ 2 * E := by linarith [min_le_right δ (δ ^ 2 * E / 4)]
  obtain ⟨J, i, χ, w, w1, sum, goes, shows, stays, ties⟩ := every (k := k) h two (burst_one (k := k) (n₀ := n₀) h.apart M K0) (h.burst_rests two fits K) (burst_full h.apart has M K0) C T0 δ0
  have energies : ∑ j, (mean (stay G C) (χ j)).re = E := by
    have a := stays fun _ => 0
    rw [Finset.sum_congr rfl fun j _ => by rw [later (stay G C) 1 0 (fun x => by rw [one_smul, h.stay_ticks]), one_mul], burst_stay h.apart K0 cap] at a
    rw [← Complex.re_sum, a, Complex.ofReal_re]
  refine ⟨J, i, χ, w, w1, sum, fun t => (goes t).trans (pow_le_pow_left₀ δ0.le (min_le_left _ _) 2), shows, energies, fun t => ?_⟩
  obtain ⟨c, hc, big⟩ := burst_tied (k := k) (n₀ := n₀) h.apart K0 cap
  rw [adjoint_inner_right] at hc
  rw [hc] at ties
  set d : J → ℂ := fun j => mean (grow G C) (χ j) with hd
  set q : J → ℂ := fun j => 2 * (conj (w j) * d j) with hq
  have qle : ∀ j, ‖q j‖ ≤ (mean (stay G C) (χ j)).re := fun j => by
    rw [hq]
    simp only [norm_mul, RCLike.norm_conj, w1, one_mul, Complex.norm_ofNat]
    exact swing_le C (χ j)
  have qsum : E - (2 * E / K + 2 * δ') ≤ (∑ j, q j).re := by
    have a := (Complex.abs_re_le_norm _).trans ties
    rw [Complex.sub_re, Complex.ofReal_re] at a
    have b := (abs_le.mp a).1
    have e : (∑ j, q j).re = 2 * (∑ j, conj (w j) * mean (grow G C) (χ j)).re := by
      rw [hq, ← Finset.mul_sum, Complex.mul_re]
      simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      rfl
    rw [e]
    linarith
  refine (Finset.sum_le_sum fun j _ => ?_).trans ((near qle energies qsum).trans ?_)
  · set z := w j * turn (-2 * t j) with hz
    have z1 : ‖z‖ = 1 := by rw [norm_mul, w1, turn_norm, one_mul]
    have ww : w j * conj (w j) = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, w1]; simp
    have e : (mean (square G C) (law f R (t j) (χ j))).re - (mean (stay G C) (χ j)).re * (1 + z.re) = (z * (q j - ((mean (stay G C) (χ j)).re : ℂ))).re := by
      have a : z * q j = 2 * (turn (-2 * t j) * d j) := by
        rw [hz, hq]
        linear_combination (2 * turn (-2 * t j) * d j) * ww
      rw [h.follows, mul_sub, a, Complex.add_re, Complex.ofReal_re, Complex.sub_re, Complex.re_mul_ofReal]
      have : (2 * (turn (-2 * t j) * d j)).re = 2 * (turn (-2 * t j) * d j).re := by rw [Complex.mul_re]; simp
      rw [this]
      ring
    rw [e]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, z1, one_mul, norm_sub_rev]
  · refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have s : (2 / √K) ^ 2 = 4 / (K : ℝ) := by rw [div_pow, Real.sq_sqrt Kp.le]; norm_num
    have x : 0 ≤ 2 / √(K : ℝ) * δ := by positivity
    have y : ((2 / √K + δ) * E) ^ 2 = (4 / K + 2 * (2 / √K * δ) + δ ^ 2) * E ^ 2 := by rw [mul_pow, add_sq, s]; ring
    have u : 2 * E * (2 * E / K + 2 * δ') = 4 / K * E ^ 2 + E * (4 * δ') := by ring
    rw [y, u]
    nlinarith [mul_le_mul_of_nonneg_left small E0.le, mul_nonneg x (sq_nonneg E)]

/-- **There are such universes.** The size is written in its levels, and the light has one wave or more. -/
theorem sizes (r : ℝ) : Sizes (W := Store ℕ ℂ) (fun t => swing (fun m => turn ((2 * m + r) * t)) (fun _ => turn_norm _) (LinearIsometryEquiv.refl ℂ ℂ)) (fun m => only m 1) r where
  apart := by
    classical
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [only_inner, only_at]
    split <;> simp
  turns m t := by
    classical
    refine same fun n => ?_
    rw [swing_at, at_smul, only_at]
    split
    · next e => rw [e]; rfl
    · rw [map_zero, smul_zero, smul_zero]

end state

section usual
open Uneventful (state haar)

omit κ [Countable κ] [CompleteSpace W] in
/-- A sum of steps along lists of states at right angles is not longer than its largest number allows. -/
theorem spread {G V : ℕ → W} (hG : Orthonormal ℂ G) (hV : Orthonormal ℂ V) (s : Finset ℕ) {c : ℕ → ℝ} {b : ℝ} (b0 : 0 ≤ b) (hc : ∀ m ∈ s, |c m| ≤ b) : ‖∑ m ∈ s, (c m : ℂ) • step (G m) (V m)‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ b0 fun x => ?_
  have e : (∑ m ∈ s, (c m : ℂ) • step (G m) (V m)) x = ∑ m ∈ s, ((c m : ℂ) * ⟪G m, x⟫_ℂ) • V m := by
    rw [ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun m _ => by rw [ContinuousLinearMap.smul_apply, step_at, smul_smul]
  refine le_of_sq_le_sq ?_ (mul_nonneg b0 (norm_nonneg x))
  have n : ‖∑ m ∈ s, ((c m : ℂ) * ⟪G m, x⟫_ℂ) • V m‖ ^ 2 = ∑ m ∈ s, ‖(c m : ℂ) * ⟪G m, x⟫_ℂ‖ ^ 2 := by
    have a := hV.inner_sum (fun m => (c m : ℂ) * ⟪G m, x⟫_ℂ) (fun m => (c m : ℂ) * ⟪G m, x⟫_ℂ) s
    rw [inner_self_eq_norm_sq_to_K] at a
    have b : ∑ m ∈ s, conj ((c m : ℂ) * ⟪G m, x⟫_ℂ) * ((c m : ℂ) * ⟪G m, x⟫_ℂ) = ((∑ m ∈ s, ‖(c m : ℂ) * ⟪G m, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_inj, Complex.ofReal_pow]
    exact a.trans b
  rw [e, n, mul_pow]
  refine (Finset.sum_le_sum fun m hm => ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (hG.sum_inner_products_le (x := x) (s := s)) (sq_nonneg b)))
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc m hm) 2) (sq_nonneg _)

omit κ [Countable κ] in
/-- The squared size is at most `4 C + 2` if there are the levels up to `C`. -/
theorem square_norm (h : Orthonormal ℂ G) (C : ℕ) : ‖square G C‖ ≤ 4 * C + 2 := by
  have a : ‖stay G C‖ ≤ 2 * C + 3 / 2 := spread h h _ (by positivity) fun m hm => by
    have : (m : ℝ) ≤ C := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [abs_of_nonneg (by positivity)]
    linarith
  have b : ‖grow G C‖ ≤ C + 1 / 4 := spread h (h.comp _ (add_left_injective 1)) _ (by positivity) fun m hm => by
    have : (m : ℝ) + 1 ≤ C := by exact_mod_cast Finset.mem_range.mp hm
    rw [abs_of_nonneg (by linarith [link_ge m, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])]
    linarith [link_le m]
  refine (norm_add_le _ _).trans ?_
  have c := norm_add_le (grow G C) (adjoint (grow G C))
  rw [LinearIsometryEquiv.norm_map] at c
  linarith

/-- **But in nearly all universes of this kind a single wave does not show that the size changes.** Take a list of `D ≥ 2` different patterns of quanta, each with the level of the size that belongs to it. Each of them obeys the constraint, and so does every combination of them. Let every pattern have at least `N - 1` quanta in the wave `k`. Ask this wave for the time, with `N` marks on its dial. Take all combinations of length one, with the average that prefers none. The share of them in which the mean squared size, for some answer of the wave, differs by `η` or more from its mean in the whole state is at most `N ^ 2 (4 C + 2) ^ 2 / ((D - 1) η ^ 2)`, where `C` is the highest level that is used. (The bound holds for every `C`, but only if all `m i` are at most `C`, `square G C` is the squared size.) So the universes of `big_bang` are special ones. -/
theorem mostly_still [DecidableEq κ] (h : Sizes R G r) (k : κ) {ι : Type*} [Fintype ι] [DecidableEq ι] (two : 2 ≤ Fintype.card ι) {n : ι → κ →₀ ℕ} (apart : Function.Injective n) {m : ι → ℕ} (fits : ∀ i, energy f (n i) = 2 * m i + r) (C : ℕ) {N : ℕ} (N0 : N ≠ 0) (enough : ∀ i, N - 1 ≤ n i k) {η : ℝ} (η0 : 0 < η) {ψ : EuclideanSpace ℂ ι} (one : ‖ψ‖ = 1) :
    (∀ (x : ι → ℂ) t, law f R t (state (fun i => only (n i) (G (m i))) x) = state (fun i => only (n i) (G (m i))) x) ∧
      (haar ι ψ).real {x | ∃ z : ℂ, ‖z‖ = 1 ∧ η ≤ ‖mean (square G C) (Within.ask (hand k) N z (state (fun i => only (n i) (G (m i))) x)) - mean (square G C) (state (fun i => (only (n i) (G (m i)) : Field κ W)) x)‖} ≤ N ^ 2 * (4 * C + 2) ^ 2 / ((Fintype.card ι - 1) * η ^ 2) := by
  have orth : Orthonormal ℂ fun i => (only (n i) (G (m i)) : Field κ W) := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [only_inner, only_at]
    by_cases ij : i = j
    · subst ij
      rw [if_pos rfl, if_pos rfl, inner_self_eq_norm_sq_to_K, h.apart.1]
      simp
    · rw [if_neg ij, if_neg fun e => ij (apart e), inner_zero_right]
  refine ⟨fun x t => ?_, ?_⟩
  · rw [state, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have z : (2 * m i + r) * t + -energy f (n i) * t = 0 := by rw [fits]; ring
    rw [map_smul, law_only, h.turns, only_smul, smul_smul (turn _), ← turn_add, z]
    simp [turn]
  · have com : beside (κ := κ) (square G C) * hand k = hand k * beside (square G C) := by rw [hand_take]; exact (beside_take _ _).eq
    have com' : beside (κ := κ) (square G C) * adjoint (hand (W := W) k) = adjoint (hand (W := W) k) * beside (square G C) := by rw [hand_take]; exact (beside_put _ _).eq
    refine (Uneventful.asked (Uneventful.haar_fair one) two orth (fun i => Uneventful.counted k _ _) (swap_small _ _) com com' (Uneventful.wave_keeps k (N - 1) n _ enough orth) N0 η0).trans ?_
    have D : (0 : ℝ) < Fintype.card ι - 1 := by
      have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast two
      linarith
    have small : ‖beside (κ := κ) (square G C)‖ ≤ 4 * C + 2 := (beside_norm (κ := κ) (square G C)).trans (square_norm h.apart C)
    have sq : ‖beside (κ := κ) (square G C)‖ ^ 2 ≤ (4 * C + 2) ^ 2 := pow_le_pow_left₀ (beside (κ := κ) (square G C)).opNorm_nonneg small 2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sq (sq_nonneg _)) (by positivity)

end usual

#print axioms part_at
#print axioms step_at
#print axioms crossing
#print axioms Sizes.sees
#print axioms Sizes.grow_ticks
#print axioms Sizes.stay_ticks
#print axioms later
#print axioms mean_square
#print axioms mean_stay
#print axioms mean_grow
#print axioms Sizes.follows
#print axioms Sizes.moves
#print axioms gravity_waves
#print axioms link_le
#print axioms link_ge
#print axioms swing_le
#print axioms square_nonneg
#print axioms near
#print axioms only_smul
#print axioms grow_level
#print axioms stay_level
#print axioms terms
#print axioms burst_inner
#print axioms burst_one
#print axioms Sizes.burst_rests
#print axioms burst_stay
#print axioms burst_tied
#print axioms burst_full
#print axioms law_alone
#print axioms every
#print axioms big_bang
#print axioms sizes
#print axioms spread
#print axioms square_norm
#print axioms mostly_still
end Friedmann
