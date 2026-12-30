import ModularTime.GowEstimate
import ModularTime.GowBudget
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter Finset
open scoped Topology

/-!
# Sharp finite-`N` minimax area resolution across the propagating window `[3, 5)`

Resolves the finite-budget statistical problem left open in `AREA.md` on the
**calibrated sheared scaled oscillator algebra**
`(X_k, Y_k) = (√(kt) q_k, ∂_t(√t q_k)/√k) = (√(kt) q_k, p_k/√(kt) + X_k/(2kt))`
over a bounded-below area domain `t ≥ t₀ > 0` (at fixed budget `E > 0` and
`N ≥ N₀(E, t₀)`): under an explicit weighted excitation budget
`∑_{k=1}^N k^p e_k(t) ≤ E` with `p ∈ [3, 5)`, the optimal inverse-area
resolution scales **exactly** as

  `Θ(√(E / W_N(p)))`,   where `W_N(p) = ∑_{k=1}^N k^{p-4}`

(`Θ(√(E / log N))` at `p = 3`, and `Θ(√(E / N^{p-3}))` for `3 < p < 5`,
verified two-sidedly in `signalWeight_three_ge_log`, `signalWeight_three_le_log`,
`signalWeight_four_eq`, and `signalWeight_poly_bounds`).

- **Upper bound (`budget_estimator_error`):** weighting the fixed binary cosine
  detector probabilities (which depend only on `X_k`) by `w_k = k^{p-2}`
  achieves state error `≤ √(E / (8 W_N(p)))` plus explicit deterministic
  curvature bias `O(t₀⁻⁴ B_N(p) / W_N(p))`.
- **Matching lower bound (`minimax_squeezed_lower`, `minimax_cov_estimator_lower`):**
  for any two trajectories `w₁, w₂ : Waves` at areas `t₁, t₂ ≥ t₀` with
  `|t₁⁻² - t₂⁻²| = 8 √(E / W_N(p))` realizing the `t₂`-vacuum `(X_k, Y_k)`
  covariance on modes `1..N` (`squeezeCost_eq_excess`; existence of such
  trajectories follows from the linear mode equations conserving `P Q - R²`,
  and existence of `t₁, t₂ ≥ t₀` holds once `8 √(E / W_N(p)) < t₀⁻²`), Lean
  derives weighted `Moments.excess` budgets `≤ E` and `= 0` together with
  **equal `N`-mode `(X_k, Y_k)` covariance data**
  `modeLaw w₁ t₁ N = modeLaw w₂ t₂ N`, forcing worst-case error
  `≥ 4 √(E / W_N(p))` for every estimator of the `N`-mode `(X_k, Y_k)` law
  (and hence, for zero-mean Gaussian states, every measurement on the
  `(X_k, Y_k)` Weyl algebra of modes `1..N`; note that the lower bound does NOT
  hold on raw `(q_k, p_k)` or the unsheared pair `(X_k, p_k/√(kt))`).
-/

variable {s t p E : ℝ}

/-- Signal weight sum `W_N(p) = ∑_{k=1}^N k^{p-4}`. -/
def signalWeight (p : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, (tick i) ^ (4 - p)

/-- Bias weight sum `B_N(p) = ∑_{k=1}^N k^{p-6}`. -/
def biasWeight (p : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ range N, (tick i) ^ (6 - p)

/-- Optimal `p`-weighted linear estimator of `signal t = exp(-1/4) / (64 t²)`. -/
def optSignal (p : ℝ) (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ range N, (tick i) ^ (2 - p) * (f i - fringe 1)) / signalWeight p N

theorem signalWeight_pos (p : ℝ) {N : ℕ} (hN : 0 < N) : 0 < signalWeight p N := by
  unfold signalWeight
  exact Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (tick_pos i) _)
    (Finset.nonempty_range_iff.mpr hN.ne')

/-- Elementary quadratic upper bound `exp y ≤ 1 + y + 2 y²` for `y ≤ 1/2`. -/
theorem exp_quad_upper {y : ℝ} (h1 : y ≤ 1 / 2) :
    exp y ≤ 1 + y + 2 * y^2 := by
  have hneg : 1 - y ≤ exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hexp : 0 < exp y := exp_pos y
  have hprod : (1 - y) * exp y ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hneg hexp.le
    rwa [exp_neg, inv_mul_cancel₀ hexp.ne'] at this
  have halg : 1 ≤ (1 - y) * (1 + y + 2 * y^2) := by
    have : (1 - y) * (1 + y + 2 * y^2) - 1 = y^2 * (1 - 2 * y) := by ring
    nlinarith [sq_nonneg y]
  have hpos : 0 < 1 - y := by linarith
  exact le_of_mul_le_mul_left (hprod.trans halg) hpos

/-- Elementary quadratic curvature error of `fringe(1 - u)` for `u ≤ 1`. -/
theorem fringe_linear_error {u : ℝ} (h1 : u ≤ 1) :
    |fringe (1 - u) - fringe 1 - exp (-1 / 4) / 8 * u| ≤ u^2 / 16 := by
  have hdiff : fringe (1 - u) - fringe 1 = exp (-1 / 4) / 2 * (exp (u / 4) - 1) := by
    unfold fringe
    have hmul : exp (-(1 - u) / 4) = exp (-1 / 4) * exp (u / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hmul]; ring
  have hlo : 1 + u / 4 ≤ exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
  have hhi : exp (u / 4) ≤ 1 + u / 4 + 2 * (u / 4)^2 :=
    exp_quad_upper (by linarith)
  have he : exp (-1 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hepos : 0 < exp (-1 / 4) := exp_pos _
  rw [hdiff]
  have hnn : 0 ≤ exp (-1 / 4) / 2 * (exp (u / 4) - 1) - exp (-1 / 4) / 8 * u := by nlinarith
  rw [abs_of_nonneg hnn]
  have hstep : exp (-1 / 4) / 2 * (exp (u / 4) - 1) - exp (-1 / 4) / 8 * u ≤
      exp (-1 / 4) * (u^2 / 16) := by nlinarith
  nlinarith [sq_nonneg u]

/-- Elementary quadratic error of `1 - reference h t` relative to `h² / (8 t²)`. -/
theorem reference_linear_error {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    |(1 - reference h t) - h^2 / (8 * t^2)| ≤ 3 * h^4 / (64 * t^4) := by
  set r := rate h t
  have hr1 : 1 ≤ r := rate_one h t
  have hrp : 0 < r := rate_pos h t
  have hsq : (r - 1) * (r + 1) = h^2 / (4 * t^2) := by
    rw [mul_comm, ← sq_sub_sq]; dsimp only [r]; rw [rate_sq, q]; field_simp; ring
  have hu : 1 - reference h t = h^2 / (4 * t^2 * r * (r + 1)) := by
    unfold reference
    change 1 - r⁻¹ = h^2 / (4 * t^2 * r * (r + 1))
    have h4 : (r - 1) * (r + 1) * (4 * t^2) = h^2 := by
      have := congrArg (· * (4 * t^2)) hsq
      field_simp at this
      linarith only [this]
    field_simp
    linarith only [h4]
  have hrem : (1 - reference h t) - h^2 / (8 * t^2) =
      -(h^2 / (8 * t^2)) * ((r * (r + 1) - 2) / (r * (r + 1))) := by
    rw [hu]; field_simp; ring
  have hrle : r - 1 ≤ h^2 / (8 * t^2) := by
    have h2 : 2 * (r - 1) ≤ (r + 1) * (r - 1) := mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr1)
    rw [mul_comm (r + 1), hsq] at h2
    have hhalf : h^2 / (4 * t^2) = 2 * (h^2 / (8 * t^2)) := by ring
    linarith only [h2, hhalf]
  have hrr : r * (r + 1) - 2 = (r - 1) * (r + 2) := by ring
  have hfrac : (r * (r + 1) - 2) / (r * (r + 1)) ≤ 3 * h^2 / (8 * t^2) := by
    rw [hrr]
    have hnum : (r - 1) * (r + 2) ≤ (h^2 / (8 * t^2)) * (r + 2) :=
      mul_le_mul_of_nonneg_right hrle (by linarith)
    have hratio : (r + 2) / (r * (r + 1)) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    calc (r - 1) * (r + 2) / (r * (r + 1))
        ≤ (h^2 / (8 * t^2)) * ((r + 2) / (r * (r + 1))) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ (h^2 / (8 * t^2)) * 3 := by gcongr
      _ = 3 * h^2 / (8 * t^2) := by ring
  have hfrac_nn : 0 ≤ (r * (r + 1) - 2) / (r * (r + 1)) := by
    rw [hrr]; exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (by linarith)) (by positivity)
  rw [hrem, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg hfrac_nn]
  calc h^2 / (8 * t^2) * ((r * (r + 1) - 2) / (r * (r + 1)))
      ≤ h^2 / (8 * t^2) * (3 * h^2 / (8 * t^2)) := by gcongr
    _ = 3 * h^4 / (64 * t^4) := by ring

/-- Pointwise deterministic curvature bias of `fringe (base t n)` relative to
`fringe 1 + signal t * (tick n)²`: bounded explicitly by `h⁴ / (16 t⁴)`. -/
theorem mode_curvature_bias {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    |fringe (reference h t) - fringe 1 - signal t * h^2| ≤ h^4 / (16 * t^4) := by
  set u := 1 - reference h t
  have hr1 : 1 ≤ rate h t := rate_one h t
  have hrp : 0 < rate h t := rate_pos h t
  have hu0 : 0 ≤ u := by
    dsimp only [u]; unfold reference
    have : (rate h t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
    linarith
  have hu1 : u ≤ 1 := by
    dsimp only [u]; unfold reference
    have : 0 < (rate h t)⁻¹ := inv_pos.mpr hrp
    linarith
  have hule : u ≤ h^2 / (8 * t^2) := by
    have hsq : (rate h t - 1) * (rate h t + 1) = h^2 / (4 * t^2) := by
      rw [mul_comm, ← sq_sub_sq, rate_sq, q]; field_simp; ring
    have h1 : u = (rate h t - 1) / rate h t := by
      dsimp only [u]; unfold reference; field_simp
    have h2 : rate h t - 1 ≤ h^2 / (8 * t^2) := by
      have h2' : 2 * (rate h t - 1) ≤ (rate h t + 1) * (rate h t - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hr1)
      rw [mul_comm (rate h t + 1), hsq] at h2'
      have hhalf : h^2 / (4 * t^2) = 2 * (h^2 / (8 * t^2)) := by ring
      linarith only [h2', hhalf]
    rw [h1]
    exact (div_le_self (sub_nonneg.mpr hr1) hr1).trans h2
  have hfl := fringe_linear_error hu1
  have hrl := reference_linear_error hh ht
  have he : exp (-1 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hrew : fringe (reference h t) - fringe 1 - signal t * h^2 =
      (fringe (1 - u) - fringe 1 - exp (-1 / 4) / 8 * u) +
      exp (-1 / 4) / 8 * (u - h^2 / (8 * t^2)) := by
    have : 1 - u = reference h t := by dsimp only [u]; ring
    rw [this]; unfold signal; ring
  rw [hrew]
  calc |(fringe (1 - u) - fringe 1 - exp (-1 / 4) / 8 * u) +
        exp (-1 / 4) / 8 * (u - h^2 / (8 * t^2))|
      ≤ |fringe (1 - u) - fringe 1 - exp (-1 / 4) / 8 * u| +
        |exp (-1 / 4) / 8 * (u - h^2 / (8 * t^2))| := abs_add_le _ _
    _ ≤ u^2 / 16 + exp (-1 / 4) / 8 * (3 * h^4 / (64 * t^4)) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < exp (-1 / 4) / 8)]
        gcongr
    _ ≤ (h^2 / (8 * t^2))^2 / 16 + 1 / 8 * (3 * h^4 / (64 * t^4)) := by
        gcongr
    _ = 7 * h^4 / (1024 * t^4) := by ring
    _ ≤ h^4 / (16 * t^4) := by
        have : 0 < h^4 / t^4 := by positivity
        linarith [show 7 * h^4 / (1024 * t^4) = (7 / 1024) * (h^4 / t^4) by ring,
          show h^4 / (16 * t^4) = (1 / 16) * (h^4 / t^4) by ring]

/-- **Upper bound (budget-optimal weighted estimator):** for ANY probability panel
`f` obeying `(f n - fringe (base t n))² ≤ e n / 8` and finite budget
`∑_{n < N} (tick n)^{-p} e n ≤ E`, the `k^{p-2}`-weighted estimator achieves
`√(E / (8 W_N(p)))` unknown-state error plus explicit `O(B_N(p) / W_N(p))`
curvature bias. -/
theorem budget_estimator_error {f e : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (ht : 0 < t)
    (hresp : ∀ i < N, (f i - fringe (base t i))^2 ≤ e i / 8)
    (hbud : ∑ i ∈ range N, (tick i) ^ (-p) * e i ≤ E) :
    |optSignal p f N - signal t| ≤
      √(E / (8 * signalWeight p N)) +
      (1 / (16 * t^4)) * (biasWeight p N / signalWeight p N) := by
  have hW : 0 < signalWeight p N := signalWeight_pos p hN
  -- Split numerator into state deviation + deterministic curvature bias.
  have hsplit : optSignal p f N - signal t =
      (∑ i ∈ range N, (tick i) ^ (2 - p) * (f i - fringe (base t i))) / signalWeight p N +
      (∑ i ∈ range N, (tick i) ^ (2 - p) *
        (fringe (base t i) - fringe 1 - signal t * (tick i)^2)) / signalWeight p N := by
    unfold optSignal
    rw [← add_div, ← Finset.sum_add_distrib, div_sub' hW.ne']
    unfold signalWeight
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hpow : (tick i) ^ (4 - p) = (tick i) ^ (2 - p) * (tick i) ^ 2 := by
      rw [← Real.rpow_natCast (tick i) 2, ← Real.rpow_add (tick_pos i)]
      congr 1; norm_num; ring
    rw [hpow]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Cauchy–Schwarz bound on the state-error sum.
    rw [abs_div, abs_of_pos hW]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range N)
      (fun i => (tick i) ^ ((4 - p) / 2))
      (fun i => (tick i) ^ (-p / 2) * |f i - fringe (base t i)|)
    have hlhs : |∑ i ∈ range N, (tick i) ^ (2 - p) * (f i - fringe (base t i))| ≤
        ∑ i ∈ range N, (tick i) ^ ((4 - p) / 2) *
          ((tick i) ^ (-p / 2) * |f i - fringe (base t i)|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hp_i := tick_pos i
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_i _), ← mul_assoc,
        ← Real.rpow_add hp_i]
      have : (4 - p) / 2 + -p / 2 = 2 - p := by ring
      rw [this]
    have hrhs1 : (∑ i ∈ range N, ((tick i) ^ ((4 - p) / 2))^2) = signalWeight p N := by
      unfold signalWeight
      apply Finset.sum_congr rfl; intro i _
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (tick_pos i).le]
      congr 1; ring
    have hrhs2 : (∑ i ∈ range N, ((tick i) ^ (-p / 2) * |f i - fringe (base t i)|)^2) ≤ E / 8 := by
      calc ∑ i ∈ range N, ((tick i) ^ (-p / 2) * |f i - fringe (base t i)|)^2
          = ∑ i ∈ range N, (tick i) ^ (-p) * (f i - fringe (base t i))^2 := by
            apply Finset.sum_congr rfl; intro i _
            rw [mul_pow, sq_abs, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (tick_pos i).le]
            congr 2; ring
        _ ≤ ∑ i ∈ range N, (tick i) ^ (-p) * (e i / 8) := by
            apply Finset.sum_le_sum; intro i hi
            exact mul_le_mul_of_nonneg_left (hresp i (Finset.mem_range.mp hi))
              (Real.rpow_nonneg (tick_pos i).le _)
        _ = (∑ i ∈ range N, (tick i) ^ (-p) * e i) / 8 := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ E / 8 := by gcongr
    have hsq_num : (|∑ i ∈ range N, (tick i) ^ (2 - p) * (f i - fringe (base t i))|)^2 ≤
        signalWeight p N * (E / 8) := by
      calc _ ≤ (∑ i ∈ range N, (tick i) ^ ((4 - p) / 2) *
              ((tick i) ^ (-p / 2) * |f i - fringe (base t i)|))^2 :=
            pow_le_pow_left₀ (abs_nonneg _) hlhs 2
        _ ≤ (∑ i ∈ range N, ((tick i) ^ ((4 - p) / 2))^2) *
            (∑ i ∈ range N, ((tick i) ^ (-p / 2) * |f i - fringe (base t i)|)^2) := hcs
        _ ≤ signalWeight p N * (E / 8) := by rw [hrhs1]; gcongr
    have hsq_div : (|∑ i ∈ range N, (tick i) ^ (2 - p) * (f i - fringe (base t i))| /
        signalWeight p N)^2 ≤ E / (8 * signalWeight p N) := by
      rw [div_pow]
      calc _ ≤ (signalWeight p N * (E / 8)) / (signalWeight p N)^2 :=
            div_le_div_of_nonneg_right hsq_num (sq_nonneg _)
        _ = E / (8 * signalWeight p N) := by field_simp
    exact Real.le_sqrt_of_sq_le hsq_div
  · -- Deterministic curvature bias bound.
    rw [abs_div, abs_of_pos hW]
    have hnum : |∑ i ∈ range N, (tick i) ^ (2 - p) *
        (fringe (base t i) - fringe 1 - signal t * (tick i)^2)| ≤
        (1 / (16 * t^4)) * biasWeight p N := by
      unfold biasWeight
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hp_i := tick_pos i
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp_i _)]
      have hmb := mode_curvature_bias hp_i ht
      calc (tick i) ^ (2 - p) * |fringe (base t i) - fringe 1 - signal t * (tick i)^2|
          ≤ (tick i) ^ (2 - p) * ((tick i)^4 / (16 * t^4)) :=
            mul_le_mul_of_nonneg_left hmb (Real.rpow_nonneg hp_i.le _)
        _ = 1 / (16 * t^4) * ((tick i) ^ (2 - p) * (tick i)^4) := by ring
        _ = 1 / (16 * t^4) * (tick i) ^ (6 - p) := by
            congr 1
            rw [← Real.rpow_natCast (tick i) 4, ← Real.rpow_add hp_i]
            congr 1; norm_num; ring
    calc _ ≤ ((1 / (16 * t^4)) * biasWeight p N) / signalWeight p N :=
          div_le_div_of_nonneg_right hnum hW.le
      _ = 1 / (16 * t^4) * (biasWeight p N / signalWeight p N) := by ring

/-- Exact squeezing excess when a state at area `t₁` is squeezed to the
instantaneous vacuum covariance of area `t₂` on mode `h`. -/
def squeezeCost (t₁ t₂ h : ℝ) : ℝ :=
  rate h t₁ / rate h t₂ + rate h t₂ / rate h t₁ - 2

/-- Direct link between `squeezeCost` and `Moments.excess`: any physical moment
trajectory `m : Moments h` whose scaled-variable covariance at slice `t₁`
equals the `t₂`-vacuum covariance `(P, Q, R) = (1/r₂, r₂, 0)` (which saturates
Heisenberg uncertainty `P * Q = 1 + R²`) has `m.excess t₁ = squeezeCost t₁ t₂ h`. -/
theorem squeezeCost_eq_excess {h t₁ t₂ : ℝ} (m : Moments h)
    (hP : m.P t₁ = (rate h t₂)⁻¹) (hQ : m.Q t₁ = rate h t₂) :
    m.excess t₁ = squeezeCost t₁ t₂ h := by
  unfold Moments.excess Moments.load squeezeCost
  rw [hP, hQ]; simp only [div_eq_mul_inv]

theorem squeezeCost_nonneg (t₁ t₂ h : ℝ) : 0 ≤ squeezeCost t₁ t₂ h := by
  have r1 := rate_pos h t₁
  have r2 := rate_pos h t₂
  have h1 : squeezeCost t₁ t₂ h = (rate h t₁ - rate h t₂)^2 / (rate h t₁ * rate h t₂) := by
    unfold squeezeCost; field_simp; ring
  rw [h1]; positivity

/-- Sharp modewise squeezing-cost bound `squeezeCost t₁ t₂ h ≤ (t₁⁻² - t₂⁻²)² h⁴ / 64`. -/
theorem squeezeCost_le {t₁ t₂ h : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) :
    squeezeCost t₁ t₂ h ≤ (t₁⁻¹^2 - t₂⁻¹^2)^2 * h^4 / 64 := by
  set r1 := rate h t₁
  set r2 := rate h t₂
  have hr1 : 1 ≤ r1 := rate_one h t₁
  have hr2 : 1 ≤ r2 := rate_one h t₂
  have hp1 : 0 < r1 := rate_pos h t₁
  have hp2 : 0 < r2 := rate_pos h t₂
  have hsq : (r1 - r2) * (r1 + r2) = h^2 * (t₁⁻¹^2 - t₂⁻¹^2) / 4 := by
    rw [mul_comm, ← sq_sub_sq]; dsimp only [r1, r2]; rw [rate_sq, rate_sq, q, q]
    field_simp; ring
  have hcost : squeezeCost t₁ t₂ h = (r1 - r2)^2 / (r1 * r2) := by
    unfold squeezeCost
    have h1' : rate h t₁ ≠ 0 := hp1.ne'
    have h2' : rate h t₂ ≠ 0 := hp2.ne'
    dsimp only [r1, r2]
    field_simp [h1', h2']
    ring
  have hprod : 4 ≤ r1 * r2 * (r1 + r2)^2 := by
    have hsum : (2 : ℝ) ≤ r1 + r2 := by linarith
    have h4 : (4 : ℝ) ≤ (r1 + r2)^2 := by nlinarith
    have h12 : (1 : ℝ) ≤ r1 * r2 := one_le_mul_of_one_le_of_one_le hr1 hr2
    nlinarith
  have hrew : squeezeCost t₁ t₂ h =
      ((r1 - r2) * (r1 + r2))^2 / (r1 * r2 * (r1 + r2)^2) := by
    rw [hcost]; field_simp
  rw [hrew, hsq]
  calc (h^2 * (t₁⁻¹^2 - t₂⁻¹^2) / 4)^2 / (r1 * r2 * (r1 + r2)^2)
      ≤ (h^2 * (t₁⁻¹^2 - t₂⁻¹^2) / 4)^2 / 4 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hprod
    _ = (t₁⁻¹^2 - t₂⁻¹^2)^2 * h^4 / 64 := by ring

/-- Total weighted budget of squeezing modes `1..N` from area `t₁` to match the
exact vacuum covariance of area `t₂` on all `N` modes. -/
theorem prefix_squeeze_budget {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (p : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (tick i) ^ (-p) * squeezeCost t₁ t₂ (tick i) ≤
      (t₁⁻¹^2 - t₂⁻¹^2)^2 / 64 * signalWeight p N := by
  unfold signalWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  have hp_i := tick_pos i
  calc (tick i) ^ (-p) * squeezeCost t₁ t₂ (tick i)
      ≤ (tick i) ^ (-p) * ((t₁⁻¹^2 - t₂⁻¹^2)^2 * (tick i)^4 / 64) :=
        mul_le_mul_of_nonneg_left (squeezeCost_le h1 h2) (Real.rpow_nonneg hp_i.le _)
    _ = (t₁⁻¹^2 - t₂⁻¹^2)^2 / 64 * ((tick i) ^ (-p) * (tick i)^4) := by ring
    _ = (t₁⁻¹^2 - t₂⁻¹^2)^2 / 64 * (tick i) ^ (4 - p) := by
        congr 1
        rw [← Real.rpow_natCast (tick i) 4, ← Real.rpow_add hp_i]
        congr 1; norm_num; ring

/-- **Matching minimax lower bound:** whenever two areas `t₁, t₂` satisfy
`|t₁⁻² - t₂⁻²| = 8 √(E / W_N(p))`, the squeezed state at `t₁` has budget `≤ E`
and matches the vacuum at `t₂` identically on all modes `1..N`. Consequently,
**no** estimator `θ` based on modes `1..N` can have worst-case error below
`4 √(E / W_N(p))`. -/
theorem minimax_squeezed_lower {t₁ t₂ θ : ℝ} {N : ℕ}
    (hN : 0 < N) (h1 : 0 < t₁) (h2 : 0 < t₂) (hE : 0 ≤ E)
    (hsep : |t₁⁻¹^2 - t₂⁻¹^2| = 8 * √(E / signalWeight p N)) :
    (∑ i ∈ range N, (tick i) ^ (-p) * squeezeCost t₁ t₂ (tick i) ≤ E) ∧
    (4 * √(E / signalWeight p N) ≤ max |θ - t₁⁻¹^2| |θ - t₂⁻¹^2|) := by
  have hW : 0 < signalWeight p N := signalWeight_pos p hN
  constructor
  · have hsq : (t₁⁻¹^2 - t₂⁻¹^2)^2 = 64 * (E / signalWeight p N) := by
      have := congrArg (fun x : ℝ => x^2) hsep
      dsimp only at this
      rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hE hW.le)] at this
      linarith
    exact (prefix_squeeze_budget h1 h2 p N).trans (by rw [hsq]; field_simp; rfl)
  · have htri : |t₁⁻¹^2 - t₂⁻¹^2| ≤ |θ - t₁⁻¹^2| + |θ - t₂⁻¹^2| := by
      have := abs_sub_le (t₁⁻¹^2) θ (t₂⁻¹^2)
      rw [abs_sub_comm (t₁⁻¹^2) θ] at this
      exact this
    have hmax : |θ - t₁⁻¹^2| + |θ - t₂⁻¹^2| ≤ 2 * max |θ - t₁⁻¹^2| |θ - t₂⁻¹^2| := by
      linarith [le_max_left |θ - t₁⁻¹^2| |θ - t₂⁻¹^2|, le_max_right |θ - t₁⁻¹^2| |θ - t₂⁻¹^2|]
    linarith

/-- Single-mode `(X_k, Y_k)` second-moment covariance triple `(P, Q, R) = (2⟨X²⟩, 2⟨Y²⟩, ⟨XY + YX⟩)`. -/
abbrev ModeCov : Type := ℝ × ℝ × ℝ

/-- The `N`-mode `(X_k, Y_k)` covariance data on harmonics `1..N`. -/
abbrev PrefixLaw (N : ℕ) : Type := Fin N → ModeCov

/-- Instantaneous-oscillator vacuum covariance `(1/r_k(t), r_k(t), 0)` in `(X_k, Y_k)`. -/
def vacCov (t : ℝ) (n : ℕ) : ModeCov :=
  ((rate (tick n) t)⁻¹, rate (tick n) t, 0)

/-- The `N`-mode `(X_k, Y_k)` covariance data extracted from a trajectory `w : Waves` at slice `t`. -/
def modeLaw (w : Waves) (t : ℝ) (N : ℕ) : PrefixLaw N :=
  fun i => ((w i.1).P t, (w i.1).Q t, (w i.1).R t)

/-- **Derived-equality minimax lower bound on `N`-mode `(X_k, Y_k)` covariance data:**
for any two wave trajectories `w₁, w₂ : Waves` at areas `t₁, t₂ ≥ t₀ > 0` with
`|t₁⁻² - t₂⁻²| = 8 √(E / W_N(p))` such that on modes `1..N` both have `(X_k, Y_k)`
covariance equal to `vacCov t₂` (`w₁` squeezed at `t₁`, `w₂` in the instantaneous
vacuum at `t₂`), Lean **derives**:
1. Exact equality of the `N`-mode `(X_k, Y_k)` covariance laws `modeLaw w₁ t₁ N = modeLaw w₂ t₂ N`;
2. Exact weighted `Moments.excess` budgets `≤ E` for `w₁` at `t₁` and `= 0` for `w₂` at `t₂`;
3. For every estimator `est : PrefixLaw N → ℝ`, worst-case inverse-area error
   `≥ 4 √(E / W_N(p))`. -/
theorem minimax_cov_estimator_lower {N : ℕ} (est : PrefixLaw N → ℝ)
    {w₁ w₂ : Waves} {t₀ t₁ t₂ : ℝ}
    (hN : 0 < N) (ht₀ : 0 < t₀) (h1 : t₀ ≤ t₁) (h2 : t₀ ≤ t₂) (hE : 0 ≤ E)
    (hw₁ : ∀ i < N, ((w₁ i).P t₁, (w₁ i).Q t₁, (w₁ i).R t₁) = vacCov t₂ i)
    (hw₂ : ∀ i < N, ((w₂ i).P t₂, (w₂ i).Q t₂, (w₂ i).R t₂) = vacCov t₂ i)
    (hsep : |t₁⁻¹^2 - t₂⁻¹^2| = 8 * √(E / signalWeight p N)) :
    (modeLaw w₁ t₁ N = modeLaw w₂ t₂ N) ∧
    (∑ i ∈ range N, (tick i) ^ (-p) * (w₁ i).excess t₁ ≤ E) ∧
    (∑ i ∈ range N, (tick i) ^ (-p) * (w₂ i).excess t₂ = 0) ∧
    (4 * √(E / signalWeight p N) ≤
      max |est (modeLaw w₁ t₁ N) - t₁⁻¹^2| |est (modeLaw w₂ t₂ N) - t₂⁻¹^2|) := by
  have ht₁ : 0 < t₁ := ht₀.trans_le h1
  have ht₂ : 0 < t₂ := ht₀.trans_le h2
  have hlaw : modeLaw w₁ t₁ N = modeLaw w₂ t₂ N := by
    funext i
    unfold modeLaw
    rw [hw₁ i.1 i.2, hw₂ i.1 i.2]
  have hbase := minimax_squeezed_lower (θ := est (modeLaw w₂ t₂ N)) hN ht₁ ht₂ hE hsep
  have hbud₁ : ∑ i ∈ range N, (tick i) ^ (-p) * (w₁ i).excess t₁ ≤ E := by
    have heq : ∑ i ∈ range N, (tick i) ^ (-p) * (w₁ i).excess t₁ =
        ∑ i ∈ range N, (tick i) ^ (-p) * squeezeCost t₁ t₂ (tick i) := by
      apply Finset.sum_congr rfl; intro i hi
      have hci := hw₁ i (Finset.mem_range.mp hi)
      unfold vacCov at hci
      have hP : (w₁ i).P t₁ = (rate (tick i) t₂)⁻¹ := congrArg Prod.fst hci
      have hQ : (w₁ i).Q t₁ = rate (tick i) t₂ := congrArg (fun x => x.2.1) hci
      rw [squeezeCost_eq_excess (w₁ i) hP hQ]
    rw [heq]; exact hbase.1
  have hbud₂ : ∑ i ∈ range N, (tick i) ^ (-p) * (w₂ i).excess t₂ = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hci := hw₂ i (Finset.mem_range.mp hi)
    unfold vacCov at hci
    have hP : (w₂ i).P t₂ = (rate (tick i) t₂)⁻¹ := congrArg Prod.fst hci
    have hQ : (w₂ i).Q t₂ = rate (tick i) t₂ := congrArg (fun x => x.2.1) hci
    have hr := rate_pos (tick i) t₂
    have hex : (w₂ i).excess t₂ = 0 := by
      rw [squeezeCost_eq_excess (w₂ i) hP hQ]
      unfold squeezeCost; field_simp [hr.ne']; ring
    rw [hex, mul_zero]
  refine ⟨hlaw, hbud₁, hbud₂, ?_⟩
  rw [hlaw]
  exact hbase.2

/-- **Abstract equal-law lift** for any law type determined by the `(X_k, Y_k)`
covariance (e.g., zero-mean Gaussian Weyl states on modes `1..N`, where equal
`(P, Q, R)` data implies equal probability distributions on every observable in
the `(X_k, Y_k)` algebra). -/
theorem minimax_estimator_lower {Law : Type*} (est : Law → ℝ) {L₁ L₂ : Law}
    {t₀ t₁ t₂ : ℝ} {N : ℕ}
    (hN : 0 < N) (ht₀ : 0 < t₀) (h1 : t₀ ≤ t₁) (h2 : t₀ ≤ t₂) (hE : 0 ≤ E)
    (hlaw : L₁ = L₂)
    (hsep : |t₁⁻¹^2 - t₂⁻¹^2| = 8 * √(E / signalWeight p N)) :
    (∑ i ∈ range N, (tick i) ^ (-p) * squeezeCost t₁ t₂ (tick i) ≤ E) ∧
    (4 * √(E / signalWeight p N) ≤ max |est L₁ - t₁⁻¹^2| |est L₂ - t₂⁻¹^2|) := by
  rw [hlaw]
  exact minimax_squeezed_lower hN (ht₀.trans_le h1) (ht₀.trans_le h2) hE hsep

/-- Concrete scaling of `signalWeight p N`:
1. At `p = 3`, `log(N + 1) ≤ W_N(3) ≤ 1 + log N` (`N ≥ 1`).
2. At `p = 4`, `W_N(4) = N`.
3. For all `3 < p < 5` and `N ≥ 1`, two-sided polynomial bounds `Θ(N^{p-3})`. -/
theorem signalWeight_three_ge_log (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ signalWeight 3 N := by
  induction N with
  | zero => simp [signalWeight]
  | succ k ih =>
    unfold signalWeight at ih ⊢
    rw [Finset.sum_range_succ]
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        (tick k) ^ ((4 : ℝ) - 3) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [← Real.log_div hk2.ne' hk1.ne']
      have hdiv : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) = 1 + ((k : ℝ) + 1)⁻¹ := by
        push_cast; field_simp
      rw [hdiv, show (4 : ℝ) - 3 = 1 by norm_num, Real.rpow_one, tick]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((k : ℝ) + 1)⁻¹ by positivity)
      linarith
    linarith

theorem signalWeight_three_le_log {N : ℕ} (hN : 1 ≤ N) :
    signalWeight 3 N ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    unfold signalWeight
    simp [tick]
  | succ k hk ih =>
    unfold signalWeight at ih ⊢
    rw [Finset.sum_range_succ]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (tick k) ^ ((4 : ℝ) - 3) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [show (4 : ℝ) - 3 = 1 by norm_num, Real.rpow_one, tick]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
      have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(((k : ℝ) + 1)⁻¹) := by
        push_cast; field_simp; ring
      rw [hsub] at hlog
      linarith
    linarith

theorem signalWeight_four_eq (N : ℕ) : signalWeight 4 N = (N : ℝ) := by
  unfold signalWeight
  simp [Real.rpow_zero]

/-- Two-sided polynomial rate bounds on `W_N(p)` for all `p > 3`:
- For `3 < p ≤ 4`: `N^{p-3} ≤ W_N(p) ≤ N^{p-3} / (p - 3)`.
- For `4 ≤ p`: `N^{p-3} / (p - 3) ≤ W_N(p) ≤ N^{p-3}`.
In particular `W_N(p) = Θ(N^{p-3})` with explicit constants across all `p ∈ (3, 5)`. -/
theorem signalWeight_poly_bounds {p : ℝ} {N : ℕ} (hN : 1 ≤ N) (hp3 : 3 < p) :
    (p ≤ 4 → (N : ℝ) ^ (p - 3) ≤ signalWeight p N ∧
        signalWeight p N ≤ (N : ℝ) ^ (p - 3) / (p - 3)) ∧
    (4 ≤ p → (N : ℝ) ^ (p - 3) / (p - 3) ≤ signalWeight p N ∧
        signalWeight p N ≤ (N : ℝ) ^ (p - 3)) := by
  have hα : 0 < p - 3 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hterm_eq : ∀ i : ℕ, (tick i) ^ (4 - p) = ((i : ℝ) + 1) ^ (p - 4) := fun i => by
    unfold tick
    rw [Real.inv_rpow (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1), ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hpow_step : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      (p ≤ 4 → 0 < a → b ^ (p - 4) * (b - a) ≤ (b ^ (p - 3) - a ^ (p - 3)) / (p - 3)) ∧
      (4 ≤ p → (b ^ (p - 3) - a ^ (p - 3)) / (p - 3) ≤ b ^ (p - 4) * (b - a)) := by
    intro a b ha hab
    have hf_cont : ContinuousOn (fun x : ℝ => x ^ (p - 3)) (Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id (fun _ _ => Or.inr hα.le)
    have hf_deriv : ∀ x ∈ Ioo a b, HasDerivAt (fun x : ℝ => x ^ (p - 3)) ((p - 3) * x ^ (p - 4)) x := by
      intro x hx
      have hx0 : 0 < x := ha.trans_lt hx.1
      have hd : HasDerivAt (fun w : ℝ => Real.exp ((p - 3) * Real.log w))
          (Real.exp ((p - 3) * Real.log x) * ((p - 3) * x⁻¹)) x :=
        ((Real.hasDerivAt_log hx0.ne').const_mul (p - 3)).exp
      have heq_ev : (fun w : ℝ => w ^ (p - 3)) =ᶠ[𝓝 x] (fun w : ℝ => Real.exp ((p - 3) * Real.log w)) := by
        filter_upwards [Ioi_mem_nhds hx0] with w hw
        rw [Real.rpow_def_of_pos hw, mul_comm]
      have hd' : HasDerivAt (fun w : ℝ => w ^ (p - 3))
          (Real.exp ((p - 3) * Real.log x) * ((p - 3) * x⁻¹)) x :=
        hd.congr_of_eventuallyEq heq_ev
      convert hd' using 1
      rw [mul_comm (p - 3) (Real.log x), ← Real.rpow_def_of_pos hx0]
      have hpow : x ^ (p - 4) = x ^ (p - 3) * x⁻¹ := by
        rw [show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hx0]
        congr 1; ring
      rw [hpow]; ring
    constructor
    · intro hp4 ha0
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (p - 3))
          (fun x => (p - 3) * x ^ (p - 4)) hlt hf_cont hf_deriv
        have hc_pos : 0 < c := ha.trans_lt hc.1
        have hb_pos : 0 < b := ha.trans_lt hlt
        have hmono : b ^ (p - 4) ≤ c ^ (p - 4) := by
          have hneg : 0 ≤ -(p - 4) := by linarith
          have h1 : c ^ (-(p - 4)) ≤ b ^ (-(p - 4)) :=
            Real.rpow_le_rpow hc_pos.le hc.2.le hneg
          rw [Real.rpow_neg hc_pos.le, Real.rpow_neg hb_pos.le] at h1
          exact (inv_le_inv₀ (Real.rpow_pos_of_pos hc_pos _)
            (Real.rpow_pos_of_pos hb_pos _)).mp h1
        have hba : 0 < b - a := sub_pos.mpr hlt
        have heq : (b ^ (p - 3) - a ^ (p - 3)) / (p - 3) = c ^ (p - 4) * (b - a) := by
          have := congrArg (fun z => z * (b - a) / (p - 3)) hmc
          dsimp only at this
          field_simp [hba.ne', hα.ne'] at this ⊢
          linarith
        rw [heq]
        exact mul_le_mul_of_nonneg_right hmono hba.le
    · intro hp4
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (p - 3))
          (fun x => (p - 3) * x ^ (p - 4)) hlt hf_cont hf_deriv
        have hc_pos : 0 < c := ha.trans_lt hc.1
        have hmono : c ^ (p - 4) ≤ b ^ (p - 4) :=
          Real.rpow_le_rpow hc_pos.le hc.2.le (by linarith)
        have hba : 0 < b - a := sub_pos.mpr hlt
        have heq : (b ^ (p - 3) - a ^ (p - 3)) / (p - 3) = c ^ (p - 4) * (b - a) := by
          have := congrArg (fun z => z * (b - a) / (p - 3)) hmc
          dsimp only at this
          field_simp [hba.ne', hα.ne'] at this ⊢
          linarith
        rw [heq]
        exact mul_le_mul_of_nonneg_right hmono hba.le
  constructor
  · intro hp4
    constructor
    · -- Lower bound: every term `k^{p-4} ≥ N^{p-4}` since `p - 4 ≤ 0`.
      unfold signalWeight
      have hterm_ge : ∀ i ∈ range N, (N : ℝ) ^ (p - 4) ≤ (tick i) ^ (4 - p) := by
        intro i hi
        rw [hterm_eq i]
        have hi_le : ((i : ℝ) + 1) ≤ (N : ℝ) := by
          have : i + 1 ≤ N := Finset.mem_range.mp hi
          exact_mod_cast this
        have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have h1 : ((i : ℝ) + 1) ^ (-(p - 4)) ≤ (N : ℝ) ^ (-(p - 4)) :=
          Real.rpow_le_rpow hi_pos.le hi_le (by linarith)
        rw [Real.rpow_neg hi_pos.le, Real.rpow_neg hN_pos.le] at h1
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hi_pos _)
          (Real.rpow_pos_of_pos hN_pos _)).mp h1
      have hsum := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hmul : (N : ℝ) * (N : ℝ) ^ (p - 4) = (N : ℝ) ^ (p - 3) := by
        rw [show (N : ℝ) * (N : ℝ) ^ (p - 4) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (p - 4) by
          rw [Real.rpow_one], ← Real.rpow_add hN_pos]
        congr 1; ring
      rwa [hmul] at hsum
    · -- Upper bound by induction: `W_N(p) ≤ 1 + (N^{p-3} - 1) / (p - 3) ≤ N^{p-3} / (p - 3)`.
      have hstrong : ∀ m : ℕ, 1 ≤ m → signalWeight p m ≤ 1 + ((m : ℝ) ^ (p - 3) - 1) / (p - 3) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          unfold signalWeight; simp [tick]
        | succ k hk ih =>
          unfold signalWeight at ih ⊢
          rw [Finset.sum_range_succ, hterm_eq k]
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
          have hst := (hpow_step hk_pos.le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)).1 hp4 hk_pos
          have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
          rw [hsub, mul_one] at hst
          push_cast
          rw [sub_div] at ih hst ⊢
          linarith
      have h1 := hstrong N hN
      have h2 : 1 ≤ 1 / (p - 3) := by rw [le_div_iff₀ hα]; linarith
      have h3 : 1 + ((N : ℝ) ^ (p - 3) - 1) / (p - 3) ≤ (N : ℝ) ^ (p - 3) / (p - 3) := by
        rw [sub_div]; linarith
      exact h1.trans h3
  · intro hp4
    constructor
    · -- Lower bound by induction: `N^{p-3} / (p - 3) ≤ W_N(p)`.
      have hstrong : ∀ m : ℕ, (m : ℝ) ^ (p - 3) / (p - 3) ≤ signalWeight p m := by
        intro m
        induction m with
        | zero =>
          unfold signalWeight
          rw [Finset.sum_range_zero, Nat.cast_zero, Real.zero_rpow hα.ne', zero_div]
        | succ k ih =>
          unfold signalWeight at ih ⊢
          rw [Finset.sum_range_succ, hterm_eq k]
          have hst := (hpow_step (Nat.cast_nonneg k) (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)).2 hp4
          have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
          rw [hsub, mul_one] at hst
          push_cast
          rw [sub_div] at hst
          linarith
      exact hstrong N
    · -- Upper bound: every term `k^{p-4} ≤ N^{p-4}` since `p - 4 ≥ 0`.
      unfold signalWeight
      have hterm_le : ∀ i ∈ range N, (tick i) ^ (4 - p) ≤ (N : ℝ) ^ (p - 4) := by
        intro i hi
        rw [hterm_eq i]
        have hi_le : ((i : ℝ) + 1) ≤ (N : ℝ) := by
          have : i + 1 ≤ N := Finset.mem_range.mp hi
          exact_mod_cast this
        exact Real.rpow_le_rpow (by positivity) hi_le (by linarith)
      have hsum := Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hmul : (N : ℝ) * (N : ℝ) ^ (p - 4) = (N : ℝ) ^ (p - 3) := by
        rw [show (N : ℝ) * (N : ℝ) ^ (p - 4) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (p - 4) by
          rw [Real.rpow_one], ← Real.rpow_add hN_pos]
        congr 1; ring
      rwa [hmul] at hsum

end ModularTime.Gowdy
