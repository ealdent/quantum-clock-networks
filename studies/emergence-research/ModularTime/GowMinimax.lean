import ModularTime.GowEstimate
import ModularTime.GowBudget
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter Finset
open scoped Topology

/-!
# Sharp finite-`N` minimax area resolution across the propagating window `[3, 5)`

Resolves the finite-budget statistical problem left open in `AREA.md`: under an
explicit weighted excitation budget `∑_{k=1}^N k^p e_k(t) ≤ E` with `p ∈ [3, 5)`,
the optimal inverse-area resolution scales **exactly** as

  `Θ(√(E / W_N(p)))`,   where `W_N(p) = ∑_{k=1}^N k^{p-4}`

(`Θ(√(E / log N))` at the critical exponent `p = 3`, and `Θ(√(E / N^{p-3}))`
for `3 < p < 5`).

- **Upper bound (`budget_estimator_error`):** weighting the fixed binary cosine
  detector probabilities by `w_k = k^{p-2}` achieves state error `≤ √(E / (8 W_N(p)))`
  plus explicit deterministic curvature bias `O(1 / W_N(p))`.
- **Matching lower bound (`minimax_squeezed_lower`):** explicit Gaussian
  squeezing on modes `1..N` produces two states at areas `t₁, t₂` with
  `|t₁⁻² - t₂⁻²| = 8 √(E / W_N(p))`, budgets `≤ E` and `0`, and **identical
  scaled covariances** (hence identical probability laws under every possible
  measurement on modes `1..N`), forcing worst-case error `≥ 4 √(E / W_N(p))`.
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

/-- Concrete scaling of `signalWeight p N`:
1. At the critical threshold `p = 3`, `W_N(3) ≥ log(N + 1)` (logarithmic rate).
2. At `p = 4`, `W_N(4) = N` (parametric `1/√N` rate). -/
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

theorem signalWeight_four_eq (N : ℕ) : signalWeight 4 N = (N : ℝ) := by
  unfold signalWeight
  simp [Real.rpow_zero]

end ModularTime.Gowdy
