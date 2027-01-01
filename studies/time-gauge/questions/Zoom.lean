import Everywhere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- The energy constraint and a flow of space that stretches it, with the factor that the theory of constraints asks for. The two do not commute. A state that obeys both is multiplied by `exp (l t / 2)` under the flow. Such a state can be written down: one looks at a state through the flow, which moves ever lower energies into view, and takes the limit. -/
namespace Zoom
open Typical Bare Beats Filter Generate Solved Stretched MeasureTheory
open scoped InnerProductSpace Topology

/-! ### Two functions that fall off -/

theorem steps {f : ℝ → ℝ} (c : Continuous f) {b : ℤ → ℝ} (s : Summable b) (h : ∀ n : ℤ, ∀ q ∈ Set.Ico (n : ℝ) (n + 1), ‖f q‖ ≤ b n) : Integrable f := by
  have u : (⋃ n : ℤ, Set.Ico (n : ℝ) (n + 1)) = Set.univ := iUnion_Ico_intCast ℝ
  rw [← integrableOn_univ, ← u]
  refine integrableOn_iUnion_of_summable_integral_norm (fun n => (c.integrableOn_Icc (a := (n : ℝ)) (b := n + 1)).mono_set Set.Ico_subset_Icc_self) (Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) s)
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico (n : ℝ) (n + 1)) (f := fun q : ℝ => ‖f q‖) (C := b n) (by simp) fun q hq => by rw [norm_norm]; exact h n q hq
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  simp [Measure.real]

theorem decay {b : ℝ} (b0 : 0 < b) : Integrable fun q : ℝ => Real.exp (-b * |q|) := by
  have g : Summable fun n : ℕ => Real.exp b * Real.exp (-b * n) := by
    refine Summable.mul_left _ ?_
    simp only [mul_comm (-b), Real.exp_nat_mul]
    exact summable_geometric_of_lt_one (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith))
  refine steps (by fun_prop) (b := fun n => Real.exp b * Real.exp (-b * |(n : ℝ)|)) (Summable.of_nat_of_neg (by simpa using g) (by simpa using g)) fun n q hq => ?_
  show ‖Real.exp (-b * |q|)‖ ≤ Real.exp b * Real.exp (-b * |(n : ℝ)|)
  rw [Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have : |(n : ℝ)| ≤ |q| + 1 := by
    have := abs_sub_abs_le_abs_sub (n : ℝ) q
    have : |(n : ℝ) - q| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
    linarith
  nlinarith

theorem wing : Integrable fun x : ℝ => (1 + x ^ 2)⁻¹ := by
  have p : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have g : Summable fun n : ℕ => 3 * (1 + (n : ℝ) ^ 2)⁻¹ := by
    -- The sum is bounded, because `1 / (1 + n ^ 2)` is less than a difference.
    refine Summable.mul_left _ (summable_of_sum_range_le (c := 4) (fun n => (inv_pos.mpr (p _)).le) fun N => ?_)
    have : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 + (n : ℝ) ^ 2)⁻¹ ≤ 4 - 4 / ((N : ℝ) + 1) := fun N => by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        have k : (1 + (N : ℝ) ^ 2)⁻¹ ≤ 4 / ((N : ℝ) + 1) - 4 / ((N : ℝ) + 1 + 1) := by
          rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div, div_le_div_iff₀ (p _) (by positivity)]
          nlinarith [sq_nonneg ((N : ℝ) - 1), Nat.cast_nonneg (α := ℝ) N]
        push_cast; linarith
    exact (this N).trans (sub_le_self _ (by positivity))
  refine steps ((by fun_prop : Continuous fun x : ℝ => 1 + x ^ 2).inv₀ fun x => (p x).ne') (b := fun n => 3 * (1 + (n : ℝ) ^ 2)⁻¹) (Summable.of_nat_of_neg (by simpa using g) (by simpa using g)) fun n q hq => ?_
  show ‖(1 + q ^ 2)⁻¹‖ ≤ 3 * (1 + (n : ℝ) ^ 2)⁻¹
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (p q)), inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (p q) (p _)]
  nlinarith [hq.1, hq.2, sq_nonneg (2 * q - n), sq_nonneg (q + n), sq_nonneg q]

theorem scale {S : ℝ} (S0 : 0 < S) {G : ℝ → ℝ} (Gi : Integrable G) : (Integrable fun q => G (S * q)) ∧ ∫ q, G (S * q) = S⁻¹ * ∫ x, G x := by
  have e : MeasurableEmbedding (S * ·) := (Homeomorph.mulLeft₀ S S0.ne').measurableEmbedding
  have m := Real.map_volume_mul_left S0.ne'
  constructor
  · refine e.integrable_map_iff.mp ?_
    rw [m]; exact Gi.smul_measure ENNReal.ofReal_ne_top
  · rw [← e.integral_map, m, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr S0), smul_eq_mul]

/-! ### A mean that is positive -/

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J] {U V : ℝ → J →ₗᵢ[ℂ] J}

omit [CompleteSpace J] in
/-- The flow makes the energy larger or smaller. -/
theorem flow_gen (h : Stretches U V 1) (q : ℝ) (x : Dom V) : ∃ hx : U q (x : J) ∈ Dom V, gen V ⟨_, hx⟩ = ((Real.exp (-q) : ℝ) : ℂ) • U q (gen V x) := by
  refine gen_eq ?_
  have e : ∀ s, V s (U q (x : J)) = U q (V (Real.exp (-q) * s) (x : J)) := fun s => by
    rw [h.stretch, one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have a : HasDerivAt (fun s : ℝ => Real.exp (-q) * s) (Real.exp (-q)) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (Real.exp (-q))
  have b : HasDerivAt (fun s => V s (x : J)) (-Complex.I • gen V x) (Real.exp (-q) * 0) := by rw [mul_zero]; exact hasDerivAt_gen x
  have := ((U q).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (b.scomp (0 : ℝ) a)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall e)
  show U q (Real.exp (-q) • -Complex.I • gen V x) = _
  rw [← Complex.coe_smul, map_smul, map_smul, smul_comm]

omit [CompleteSpace J] in
/-- How the product of `y` and `V (m s) (U q x)` changes with `s`. -/
theorem along (h : Stretches U V 1) (y : J) (x : Dom V) (m q s : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪y, V (m * s) (U q (x : J))⟫_ℂ) (-(Complex.I * m * (Real.exp (-q) : ℝ)) * ⟪y, V (m * s) (U q (gen V x))⟫_ℂ) s := by
  obtain ⟨hx, g⟩ := flow_gen h q x
  have a : HasDerivAt (fun s : ℝ => m * s) m s := by simpa using (hasDerivAt_id s).const_mul m
  have b := (deriv_at h.second.add (hasDerivAt_gen (⟨_, hx⟩ : Dom V)) (m * s)).scomp s a
  refine (((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s b).congr_deriv ?_
  show ⟪y, m • V (m * s) (-Complex.I • gen V ⟨_, hx⟩)⟫_ℂ = _
  rw [g, ← Complex.coe_smul, map_smul, map_smul, inner_smul_right, inner_smul_right, inner_smul_right]; ring

omit [CompleteSpace J] in
/-- **What is left of the mean.** Take the mean over the energy motion, with weights that go down evenly from the middle. Two of the energy operators are used up, and what is left is made of the changes `V σ u - u`. -/
theorem fold (h : Stretches U V 1) {u u₁ : Dom V} (h₁ : (u₁ : J) = gen V u) (m q S : ℝ) :
    ((m * Real.exp (-q)) ^ 2 : ℝ) * ∫ s in (0 : ℝ)..S, ((S - s : ℝ) : ℂ) * (⟪(u : J), V (m * s) (U q (gen V u₁))⟫_ℂ + ⟪(u : J), V (m * -s) (U q (gen V u₁))⟫_ℂ) =
      ⟪V (m * S) (u : J) - u, V (m * S) (U q (u : J)) - U q (u : J)⟫_ℂ := by
  let κ : ℂ := -(Complex.I * m * (Real.exp (-q) : ℝ))
  let f : ℝ → ℂ := fun s => ⟪(u : J), V (m * s) (U q (u : J))⟫_ℂ
  let f₁ : ℝ → ℂ := fun s => ⟪(u : J), V (m * s) (U q (u₁ : J))⟫_ℂ
  let f₂ : ℝ → ℂ := fun s => ⟪(u : J), V (m * s) (U q (gen V u₁))⟫_ℂ
  have d : ∀ s, HasDerivAt f (κ * f₁ s) s := fun s => by have := along h (u : J) u m q s; rwa [← h₁] at this
  have d₁ : ∀ s, HasDerivAt f₁ (κ * f₂ s) s := fun s => along h (u : J) u₁ m q s
  have n : ∀ {g : ℝ → ℂ} {g' : ℂ} {s : ℝ}, HasDerivAt g g' (-s) → HasDerivAt (fun s => g (-s)) (-g') s := fun {g g' s} k => by
    have := k.scomp s (hasDerivAt_neg s); simpa using this
  have D : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((S - s : ℝ) : ℂ) * (κ * f₁ s - κ * f₁ (-s)) + (f s + f (-s))) (κ ^ 2 * (((S - s : ℝ) : ℂ) * (f₂ s + f₂ (-s)))) s := fun s => by
    have w : HasDerivAt (fun s : ℝ => ((S - s : ℝ) : ℂ)) (((-1 : ℝ)) : ℂ) s := ((hasDerivAt_id s).const_sub S).ofReal_comp
    refine ((w.mul (((d₁ s).const_mul κ).sub ((n (d₁ (-s))).const_mul κ))).add ((d s).add (n (d (-s))))).congr_deriv ?_
    simp only [Pi.sub_apply]
    push_cast; ring
  have c₂ : Continuous f₂ := continuous_const.inner ((h.second.cont _).comp (by fun_prop))
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := S) (fun s _ => D s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at I
  have k : κ ^ 2 = -(((m * Real.exp (-q)) ^ 2 : ℝ) : ℂ) := by
    show (-(Complex.I * m * (Real.exp (-q) : ℝ))) ^ 2 = _
    push_cast; linear_combination ((m : ℂ) * Complex.exp (-q)) ^ 2 * Complex.I_sq
  have e : f S + f (-S) - 2 * f 0 = -⟪V (m * S) (u : J) - u, V (m * S) (U q (u : J)) - U q (u : J)⟫_ℂ := by
    show ⟪(u : J), V (m * S) (U q (u : J))⟫_ℂ + ⟪(u : J), V (m * -S) (U q (u : J))⟫_ℂ - 2 * ⟪(u : J), V (m * 0) (U q (u : J))⟫_ℂ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, (V (m * S)).inner_map_map, h.second.turn, mul_zero, h.second.none, mul_neg]; ring
  have E : κ ^ 2 * (∫ s in (0 : ℝ)..S, ((S - s : ℝ) : ℂ) * (f₂ s + f₂ (-s))) = f S + f (-S) - 2 * f 0 := by
    refine I.trans ?_
    simp only [sub_self, Complex.ofReal_zero, zero_mul, neg_zero]; ring
  rw [k, e] at E
  linear_combination -E

theorem three : Real.exp 1 ≤ 3 := by
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 1) (by simp))).2
  linarith

theorem nine {q : ℝ} (hq : |q| ≤ 1) : Real.exp (3 / 2 * q) ≤ 9 ∧ 1 / 9 ≤ Real.exp (3 / 2 * q) := by
  have e9 : Real.exp 2 ≤ 9 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1, three]
  obtain ⟨a, b⟩ := abs_le.mp hq
  refine ⟨(Real.exp_le_exp.mpr (by linarith)).trans e9, ?_⟩
  have : Real.exp (-2) ≤ Real.exp (3 / 2 * q) := Real.exp_le_exp.mpr (by linarith)
  refine le_trans ?_ this
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) e9

/-- Close to the start, the exponential function minus one is about the time. -/
theorem linear {q : ℝ} (hq : |q| ≤ 1) : q ^ 2 / 9 ≤ (Real.exp q - 1) ^ 2 ∧ (Real.exp q - 1) ^ 2 ≤ 9 * q ^ 2 := by
  have e3 := three
  obtain ⟨a, b⟩ := abs_le.mp hq
  have x := Real.exp_pos q
  have y := Real.add_one_le_exp q
  have z := Real.add_one_le_exp (-q)
  have w : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have u : Real.exp q - 1 ≤ q * Real.exp q := by nlinarith
  rcases le_total 0 q with q0 | q0
  · have t : Real.exp q ≤ 3 := (Real.exp_le_exp.mpr b).trans e3
    have v : Real.exp q - 1 ≤ 3 * q := by nlinarith
    constructor <;> nlinarith
  · have t : 1 / 3 ≤ Real.exp q := by
      have : Real.exp (-q) ≤ 3 := (Real.exp_le_exp.mpr (by linarith)).trans e3
      nlinarith
    have v : Real.exp q - 1 ≤ q / 3 := by nlinarith
    constructor <;> nlinarith

omit [CompleteSpace J] in
/-- What is left of the mean, near the time zero of the flow. -/
theorem close (h : Stretches U V 1) (u : Dom V) {q ε σ : ℝ} (s₁ : ‖U q (u : J) - u‖ ≤ ε) (s₂ : ‖((Real.exp (-q) : ℝ) : ℂ) • U q (gen V u) - gen V u‖ ≤ ε) :
    ‖V σ (u : J) - u‖ ^ 2 / 2 - 4 * ε ^ 2 * σ ^ 2 / (1 + σ ^ 2) ≤ (⟪V σ (u : J) - u, V σ (U q (u : J)) - U q (u : J)⟫_ℂ).re := by
  obtain ⟨v, hv⟩ : ∃ v, v = V σ (u : J) - u := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v', v' = V σ (U q (u : J)) - U q (u : J) := ⟨_, rfl⟩
  have d₁ : ‖v' - v‖ ≤ 2 * ε := by
    have : v' - v = V σ (U q (u : J) - u) - (U q (u : J) - u) := by rw [hv, hv', map_sub]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [(V σ).norm_map]; linarith
  have d₂ : ‖v' - v‖ ≤ ε * |σ| := by
    obtain ⟨hx, g⟩ := flow_gen h q u
    have : v' - v = V σ (((⟨_, hx⟩ : Dom V) - u : Dom V) : J) - (((⟨_, hx⟩ : Dom V) - u : Dom V) : J) := by
      show _ = V σ (U q (u : J) - u) - (U q (u : J) - u); rw [hv, hv', map_sub]; abel
    rw [this, ← h.second.mirror]
    exact slow h.second.none h.second.add _ (by rw [map_sub, g]; exact s₂) (abs_nonneg _)
  have dd : ‖v' - v‖ ^ 2 / 2 ≤ 4 * ε ^ 2 * σ ^ 2 / (1 + σ ^ 2) := by
    have a₁ : ‖v' - v‖ ^ 2 ≤ (2 * ε) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) d₁ 2
    have a₂ : ‖v' - v‖ ^ 2 ≤ (ε * |σ|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) d₂ 2
    rw [mul_pow ε, sq_abs] at a₂
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right a₁ (sq_nonneg σ)
    have := mul_nonneg (sq_nonneg ε) (sq_nonneg σ)
    linarith
  have A : (⟪v, v'⟫_ℂ).re = ‖v‖ ^ 2 + (⟪v, v' - v⟫_ℂ).re := by
    conv_lhs => rw [show v' = v + (v' - v) by abel]
    rw [inner_add_right, Complex.add_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← hv, ← hv', A]
  have := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm v (v' - v)))).1
  have := sq_nonneg (‖v‖ - ‖v' - v‖)
  rw [sub_sq] at this
  linarith

omit [CompleteSpace J] in
/-- What is left of the mean is never large. -/
theorem never_large (u : J) (q σ : ℝ) : -(4 * ‖u‖ ^ 2) ≤ (⟪V σ u - u, V σ (U q u) - U q u⟫_ℂ).re := by
  have a₁ : ‖V σ u - u‖ ≤ 2 * ‖u‖ := (norm_sub_le _ _).trans (by rw [(V σ).norm_map]; linarith)
  have a₂ : ‖V σ (U q u) - U q u‖ ≤ 2 * ‖u‖ := (norm_sub_le _ _).trans (by rw [(V σ).norm_map, (U q).norm_map]; linarith)
  have := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (V σ u - u) (V σ (U q u) - U q u)))).1
  have := mul_le_mul a₁ a₂ (norm_nonneg _) (by positivity)
  linarith

/-- The weight far from the time zero of the flow. -/
theorem weight {δ q : ℝ} (δ0 : 0 < δ) (c : δ ≤ |q|) : Real.exp (3 / 2 * q) / (Real.exp q - 1) ^ 2 ≤ ((1 - Real.exp (-δ)) ^ 2)⁻¹ * Real.exp (-(1 / 2) * |q|) := by
  have δe : 0 < 1 - Real.exp (-δ) := by
    have : Real.exp (-δ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have m2 : 0 < (Real.exp q - 1) ^ 2 := by
    have : Real.exp q - 1 ≠ 0 := sub_ne_zero.mpr fun e => by rw [(Real.exp_eq_one_iff q).mp e, abs_zero] at c; linarith
    positivity
  rw [inv_mul_eq_div, div_le_div_iff₀ m2 (by positivity)]
  rcases le_total 0 q with q0 | q0
  · rw [abs_of_nonneg q0] at c ⊢
    have e₁ : Real.exp q * (1 - Real.exp (-δ)) ≤ Real.exp q - 1 := by
      have : Real.exp (-q) ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
      have w : Real.exp q * Real.exp (-q) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos q]
    have e₂ := pow_le_pow_left₀ (by positivity) e₁ 2
    calc _ = Real.exp (-(1 / 2) * q) * (Real.exp q * (1 - Real.exp (-δ))) ^ 2 := by
          rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e₂ (Real.exp_pos _).le
  · rw [abs_of_nonpos q0] at c ⊢
    have e₁ : 1 - Real.exp (-δ) ≤ -(Real.exp q - 1) := by
      have : Real.exp q ≤ Real.exp (-δ) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have e₂ := pow_le_pow_left₀ δe.le e₁ 2
    rw [neg_sq] at e₂
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) e₂ (by positivity) (Real.exp_pos _).le

/-- The error near the time zero of the flow, on a small scale. -/
theorem error {q : ℝ} (q0 : q ≠ 0) (hq : |q| ≤ 1) (S ε : ℝ) : Real.exp (3 / 2 * q) / (Real.exp q - 1) ^ 2 * (4 * ε ^ 2 * ((Real.exp q - 1) * S) ^ 2 / (1 + ((Real.exp q - 1) * S) ^ 2)) ≤ S ^ 2 * (324 * ε ^ 2 * (1 + (S * q) ^ 2)⁻¹) := by
  obtain ⟨l₁, -⟩ := linear hq
  have x9 := (nine hq).1
  have m0 : Real.exp q - 1 ≠ 0 := by rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact q0
  obtain ⟨m, hm⟩ : ∃ m, m = Real.exp q - 1 := ⟨_, rfl⟩
  rw [← hm] at m0 l₁ ⊢
  have p : 0 < 1 + (m * S) ^ 2 := by positivity
  have p' : 0 < 1 + (S * q) ^ 2 := by positivity
  have b₂ : (1 + (m * S) ^ 2)⁻¹ ≤ 9 * (1 + (S * q) ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ p p']
    have := mul_le_mul_of_nonneg_right l₁ (sq_nonneg S)
    rw [mul_pow, mul_pow]; linarith
  calc _ = Real.exp (3 / 2 * q) * (4 * ε ^ 2 * S ^ 2) * (1 + (m * S) ^ 2)⁻¹ := by field_simp
    _ ≤ 9 * (4 * ε ^ 2 * S ^ 2) * (9 * (1 + (S * q) ^ 2)⁻¹) := mul_le_mul (mul_le_mul_of_nonneg_right x9 (by positivity)) b₂ (by positivity) (by positivity)
    _ = _ := by ring

/-- On a small scale the times `(exp q - 1) S` and `S q` are the same. -/
theorem same {S σ η η' q : ℝ} (S0 : 0 < S) (S2 : 2 * (σ + η) ^ 2 < S * η') (η1 : η ≤ η' / 2) (ησ : η < σ) (hq : |q| ≤ 1) (k : S * q ∈ Set.Ioo (σ - η) (σ + η)) : |(Real.exp q - 1) * S - σ| < η' := by
  have x0 : 0 < S * q := lt_trans (by linarith) k.1
  have k' : |(Real.exp q - 1) * S - S * q| ≤ S * q ^ 2 := by
    rw [show (Real.exp q - 1) * S - S * q = S * (Real.exp q - 1 - q) by ring, abs_mul, abs_of_pos S0]; exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hq) S0.le
  have k'' : S * q ^ 2 < η' / 2 := by
    have : (S * q) ^ 2 ≤ (σ + η) ^ 2 := pow_le_pow_left₀ x0.le k.2.le 2
    refine lt_of_mul_lt_mul_left (a := S) ?_ S0.le
    calc S * (S * q ^ 2) = (S * q) ^ 2 := by ring
      _ < S * (η' / 2) := by linarith
  have k₃ : |S * q - σ| < η := abs_lt.mpr ⟨by linarith [k.1], by linarith [k.2]⟩
  calc |(Real.exp q - 1) * S - σ| ≤ |(Real.exp q - 1) * S - S * q| + |S * q - σ| := abs_sub_le _ _ _
    _ < η' := by linarith

/-- The part of the mean that is not small. -/
theorem gain {S σ η κ q x : ℝ} (κ0 : 0 < κ) (ησ : η < σ) (η0 : 0 < η) (q0 : q ≠ 0) (hq : |q| ≤ 1) (k : S * q ∈ Set.Ioo (σ - η) (σ + η)) (hx : κ ≤ x) :
    S ^ 2 * (κ / (162 * (σ + η) ^ 2)) ≤ Real.exp (3 / 2 * q) / (Real.exp q - 1) ^ 2 * (x / 2) := by
  have x0 : 0 < S * q := lt_trans (by linarith) k.1
  have q2 : 0 < q ^ 2 := by positivity
  have m2 : 0 < (Real.exp q - 1) ^ 2 := lt_of_lt_of_le (by positivity) (linear hq).1
  have t : (S * q) ^ 2 ≤ (σ + η) ^ 2 := pow_le_pow_left₀ x0.le k.2.le 2
  have p : 0 < σ + η := by linarith
  have y : S ^ 2 * (κ / (162 * (σ + η) ^ 2)) ≤ κ / (162 * q ^ 2) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left t κ0.le
    calc S ^ 2 * κ * (162 * q ^ 2) = 162 * (κ * (S * q) ^ 2) := by ring
      _ ≤ 162 * (κ * (σ + η) ^ 2) := by linarith
      _ = _ := by ring
  refine y.trans ?_
  calc κ / (162 * q ^ 2) = 1 / 9 / (9 * q ^ 2) * (κ / 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul (div_le_div₀ (Real.exp_pos _).le (nine hq).2 m2 (linear hq).2) (by linarith) (by linarith) (by positivity)

omit [CompleteSpace J] in
/-- **The mean is not zero.** For all long means together the numbers cannot vanish: near the time zero of the flow they are squares of lengths. -/
theorem positive (h : Stretches U V 1) {u : Dom V} {a : ℝ} (moves : V a (u : J) ≠ u) (R : ℝ → ℝ → ℝ)
    (hR : ∀ S q : ℝ, (Real.exp q - 1) ^ 2 * R S q = Real.exp (3 / 2 * q) * (⟪V ((Real.exp q - 1) * S) (u : J) - u, V ((Real.exp q - 1) * S) (U q (u : J)) - U q (u : J)⟫_ℂ).re)
    (int : ∀ S, 0 < S → Integrable (R S)) (zero : ∀ S, 0 < S → ∫ q, R S q = 0) : False := by
  -- A time of the energy motion after which `u` has changed.
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ 0 < ‖V σ (u : J) - u‖ := by
    refine ⟨|a|, abs_pos.mpr fun e => moves (by rw [e, h.second.none]), ?_⟩
    rw [h.second.mirror]; exact norm_pos_iff.mpr (sub_ne_zero.mpr moves)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖V σ (u : J) - u‖ ^ 2 / 2 := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  obtain ⟨η', η0', near⟩ : ∃ η > 0, ∀ s, |s - σ| < η → κ < ‖V s (u : J) - u‖ ^ 2 := by
    have c : Continuous fun s => ‖V s (u : J) - u‖ ^ 2 := (((h.second.cont _).sub continuous_const).norm).pow 2
    have k : κ < (fun s => ‖V s (u : J) - u‖ ^ 2) σ := by show κ < ‖V σ (u : J) - u‖ ^ 2; rw [hκ]; linarith [pow_pos hσ 2]
    obtain ⟨η, η0, k⟩ := Metric.eventually_nhds_iff.mp ((c.tendsto σ).eventually_const_lt k)
    exact ⟨η, η0, fun s hs => k (by rwa [Real.dist_eq])⟩
  obtain ⟨η, hη⟩ : ∃ η, η = min (η' / 2) (σ / 2) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; exact lt_min (by linarith) (by linarith)
  have η1 : η ≤ η' / 2 := by rw [hη]; exact min_le_left _ _
  have η2 : η ≤ σ / 2 := by rw [hη]; exact min_le_right _ _
  obtain ⟨P, hP⟩ : ∃ P, P = κ / (162 * (σ + η) ^ 2) := ⟨_, rfl⟩
  have P0 : 0 < P := by rw [hP]; positivity
  let W := ∫ x : ℝ, (1 + x ^ 2)⁻¹
  have W0 : 0 ≤ W := integral_nonneg fun x => by positivity
  obtain ⟨ε, ε0, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ 324 * ε ^ 2 * W < η * P := by
    refine ⟨Real.sqrt (η * P / (324 * (W + 1))), Real.sqrt_pos.mpr (by positivity), ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos η0 P0]
  -- For a short time the flow hardly changes `u` and its energy.
  obtain ⟨δ, δ0, δ1, small⟩ : ∃ δ > 0, δ ≤ 1 ∧ ∀ q, |q| < δ → ‖U q (u : J) - u‖ ≤ ε ∧ ‖((Real.exp (-q) : ℝ) : ℂ) • U q (gen V u) - gen V u‖ ≤ ε := by
    have c₁ : Continuous fun q => ‖U q (u : J) - u‖ := ((h.first.cont _).sub continuous_const).norm
    have c₂ : Continuous fun q : ℝ => ‖((Real.exp (-q) : ℝ) : ℂ) • U q (gen V u) - gen V u‖ := (((Complex.continuous_ofReal.comp (by fun_prop)).smul (h.first.cont _)).sub continuous_const).norm
    have z₁ : ‖U 0 (u : J) - u‖ < ε := by rw [h.first.none, sub_self, norm_zero]; exact ε0
    have z₂ : ‖((Real.exp (-0) : ℝ) : ℂ) • U 0 (gen V u) - gen V u‖ < ε := by rw [h.first.none, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, sub_self, norm_zero]; exact ε0
    obtain ⟨δ, δ0, k⟩ := Metric.eventually_nhds_iff.mp (((c₁.tendsto 0).eventually_lt_const z₁).and ((c₂.tendsto 0).eventually_lt_const z₂))
    refine ⟨min δ 1, lt_min δ0 one_pos, min_le_right _ _, fun q hq => ?_⟩
    have := k (y := q) (by rw [Real.dist_eq, sub_zero]; exact hq.trans_le (min_le_left _ _))
    exact ⟨this.1.le, this.2.le⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ((1 - Real.exp (-δ)) ^ 2)⁻¹ * (4 * ‖(u : J)‖ ^ 2) := ⟨_, rfl⟩
  have δe : 0 < 1 - Real.exp (-δ) := by
    have : Real.exp (-δ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have C0 : 0 ≤ C := by rw [hC]; positivity
  let E := ∫ q : ℝ, Real.exp (-(1 / 2) * |q|)
  -- A mean that is long enough.
  obtain ⟨S, S1, S2, S3⟩ : ∃ S : ℝ, (σ + η) / δ < S ∧ 2 * (σ + η) ^ 2 / η' < S ∧ C * E / (η * P) < S := by
    obtain ⟨S, hS⟩ := exists_gt (max ((σ + η) / δ) (max (2 * (σ + η) ^ 2 / η') (C * E / (η * P))))
    exact ⟨S, (le_max_left _ _).trans_lt hS, ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hS, ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hS⟩
  have S0 : 0 < S := (by positivity : 0 < (σ + η) / δ).trans S1
  rw [div_lt_iff₀ δ0] at S1
  rw [div_lt_iff₀ η0'] at S2
  rw [div_lt_iff₀ (by positivity)] at S3
  let B : Set ℝ := Set.Ioo (σ - η) (σ + η)
  let G : ℝ → ℝ := fun x => B.indicator (fun _ => P) x - 324 * ε ^ 2 * (1 + x ^ 2)⁻¹
  have Bi : Integrable (B.indicator fun _ : ℝ => P) := (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
  have Gi : Integrable G := Bi.sub (wing.const_mul _)
  have GI : η * P < ∫ x, G x := by
    have : ∫ x, G x = 2 * η * P - 324 * ε ^ 2 * W := by
      show ∫ x, (B.indicator (fun _ => P) x - 324 * ε ^ 2 * (1 + x ^ 2)⁻¹) = _
      rw [integral_sub Bi (wing.const_mul _), integral_const_mul, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul]
      have vol : volume.real B = 2 * η := by
        show (volume (Set.Ioo (σ - η) (σ + η))).toReal = _
        rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
      rw [vol]
    rw [this]; linarith
  -- The mean is larger than this function on a small scale, but for something that does not grow.
  have low : ∀ q : ℝ, q ≠ 0 → S ^ 2 * G (S * q) - C * Real.exp (-(1 / 2) * |q|) ≤ R S q := fun q q0 => by
    have m2 : 0 < (Real.exp q - 1) ^ 2 := by
      have : Real.exp q - 1 ≠ 0 := by rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]; exact q0
      positivity
    have r : R S q = Real.exp (3 / 2 * q) / (Real.exp q - 1) ^ 2 * (⟪V ((Real.exp q - 1) * S) (u : J) - u, V ((Real.exp q - 1) * S) (U q (u : J)) - U q (u : J)⟫_ℂ).re := by
      rw [div_mul_eq_mul_div, eq_div_iff m2.ne', mul_comm]; exact hR S q
    have ρ0 : 0 < Real.exp (3 / 2 * q) / (Real.exp q - 1) ^ 2 := by positivity
    have t0 : 0 ≤ C * Real.exp (-(1 / 2) * |q|) := by positivity
    have split : S ^ 2 * G (S * q) = S ^ 2 * B.indicator (fun _ => P) (S * q) - S ^ 2 * (324 * ε ^ 2 * (1 + (S * q) ^ 2)⁻¹) := mul_sub _ _ _
    rw [r, split]
    by_cases c : |q| < δ
    · have q1 : |q| ≤ 1 := c.le.trans δ1
      have a₁ := mul_le_mul_of_nonneg_left (close h u (σ := (Real.exp q - 1) * S) (small q c).1 (small q c).2) ρ0.le
      rw [mul_sub] at a₁
      have a₂ := error q0 q1 S ε
      have a₃ : S ^ 2 * B.indicator (fun _ => P) (S * q) ≤ Real.exp (3 / 2 * q) / (Real.exp q - 1) ^ 2 * (‖V ((Real.exp q - 1) * S) (u : J) - u‖ ^ 2 / 2) := by
        by_cases hq : S * q ∈ B
        · rw [Set.indicator_of_mem hq, hP]
          exact gain κ0 (by linarith) η0 q0 q1 hq (near _ (same S0 S2 η1 (by linarith) q1 hq)).le
        · rw [Set.indicator_of_notMem hq, mul_zero]; positivity
      linarith
    · have c := not_lt.mp c
      have out : S * q ∉ B := fun k => by
        have x0 : 0 < S * q := lt_trans (by linarith) k.1
        have := mul_le_mul_of_nonneg_left c S0.le
        rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, abs_of_pos x0] at this
        linarith [k.2]
      have b₁ := mul_le_mul_of_nonneg_left (never_large (U := U) (V := V) (u : J) q ((Real.exp q - 1) * S)) ρ0.le
      have b₂ := mul_le_mul_of_nonneg_right (weight δ0 c) (by positivity : 0 ≤ 4 * ‖(u : J)‖ ^ 2)
      have b₃ : 0 ≤ S ^ 2 * (324 * ε ^ 2 * (1 + (S * q) ^ 2)⁻¹) := by positivity
      rw [Set.indicator_of_notMem out, hC]
      linarith
  have Ei := decay (b := 1 / 2) (by norm_num)
  have Si : Integrable fun q => S ^ 2 * G (S * q) := (scale S0 Gi).1.const_mul _
  have le := integral_mono_ae (Si.sub (Ei.const_mul C)) (int S S0) (by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (0 : ℝ))] with q hq
    exact low q hq)
  rw [zero S S0, integral_sub' Si (Ei.const_mul C), integral_const_mul, integral_const_mul, (scale S0 Gi).2, show S ^ 2 * (S⁻¹ * ∫ x, G x) = S * ∫ x, G x by field_simp] at le
  have := mul_lt_mul_of_pos_left GI S0
  linarith

/-! ### What a flow brings into view -/

omit [CompleteSpace J] in
/-- Early in the flow, a change can hardly be seen from a state with a finite energy. -/
theorem bound (h : Stretches U V 1) (u : Dom V) (r s : ℝ) (x : J) : ‖⟪(u : J), U r (V s x - x)⟫_ℂ‖ ≤ Real.exp r * (|s| * ‖gen V u‖ * ‖x‖) := by
  have e : ⟪(u : J), U r (V s x - x)⟫_ℂ = ⟪V (-(Real.exp r * s)) (u : J) - u, U r x⟫_ℂ := by
    rw [map_sub, h.stretch, one_mul, inner_sub_left, inner_sub_right, h.second.turn, neg_neg]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(U r).norm_map, ← h.second.mirror, abs_neg, abs_mul, Real.abs_exp]
  have := slow h.second.none h.second.add u le_rfl (t := Real.exp r * |s|) (by positivity)
  calc _ ≤ ‖gen V u‖ * (Real.exp r * |s|) * ‖x‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace J] in
/-- The same for what the energy operator makes. -/
theorem late (h : Stretches U V 1) (x y : Dom V) (r : ℝ) : ‖⟪(x : J), U r (gen V y)⟫_ℂ‖ ≤ Real.exp r * (‖gen V x‖ * ‖(y : J)‖) := by
  let Φ : J →L[ℂ] ℂ := (innerSL ℂ (x : J)) ∘L (U r).toContinuousLinearMap
  have d : HasDerivAt (fun s => Φ (V s (y : J))) (Φ (-Complex.I • gen V y)) 0 := (Φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_gen y)
  have := d.le_of_lip' (C := Real.exp r * (‖gen V x‖ * ‖(y : J)‖)) (by positivity) (Eventually.of_forall fun s => by
    show ‖Φ (V s (y : J)) - Φ (V 0 (y : J))‖ ≤ _
    rw [h.second.none, ← map_sub, sub_zero, Real.norm_eq_abs]
    exact (bound h x r s (y : J)).trans (le_of_eq (by ring)))
  rw [map_smul, norm_smul, norm_neg, Complex.norm_I, one_mul] at this
  exact this

/-- What is seen of the state `d` from the state `u` at the time `r` of the flow, with the factor. -/
noncomputable def view (U : ℝ → J →ₗᵢ[ℂ] J) (u : J) (r : ℝ) (d : J) : ℂ := (Real.exp (-(1 / 2 * r)) : ℝ) * ⟪u, U r d⟫_ℂ

omit [CompleteSpace J] in
theorem view_add (u : J) (r : ℝ) (d e : J) : view U u r (d + e) = view U u r d + view U u r e := by
  unfold view; rw [map_add, inner_add_right, mul_add]

omit [CompleteSpace J] in
theorem view_smul (u : J) (r : ℝ) (z : ℂ) (d : J) : view U u r (z • d) = z * view U u r d := by
  unfold view; rw [map_smul, inner_smul_right, mul_left_comm]

omit [CompleteSpace J] in
theorem view_norm (u : J) (r : ℝ) (d : J) : ‖view U u r d‖ = Real.exp (-(1 / 2 * r)) * ‖⟪u, U r d⟫_ℂ‖ := by
  unfold view; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]

omit [CompleteSpace J] in
/-- If what is seen gets small like the energy, nothing is left. -/
theorem fade {u d : J} {K : ℝ} (hf : ∀ r, ‖⟪u, U r d⟫_ℂ‖ ≤ Real.exp r * K) : Tendsto (fun r => view U u r d) atBot (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => Real.exp (1 / 2 * r) * K) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2))).mul_const K
  refine squeeze_zero_norm (fun r => ?_) t
  rw [view_norm]
  calc _ ≤ Real.exp (-(1 / 2 * r)) * (Real.exp r * K) := mul_le_mul_of_nonneg_left (hf r) (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **The states that can be seen all the way down** to energy zero: what is seen has a limit. The energy is defined on them. -/
def Seen (U V : ℝ → J →ₗᵢ[ℂ] J) (u : J) : Submodule ℂ J where
  carrier := {d | d ∈ Dom V ∧ ∃ L, Tendsto (fun r : ℝ => view U u r d) atBot (𝓝 L)}
  zero_mem' := ⟨(Dom V).zero_mem, 0, by simp [view]⟩
  add_mem' := fun ⟨a, L, hL⟩ ⟨b, M, hM⟩ => ⟨(Dom V).add_mem a b, L + M, by simpa only [view_add] using hL.add hM⟩
  smul_mem' z _ := fun ⟨a, L, hL⟩ => ⟨(Dom V).smul_mem z a, z * L, by simpa only [view_smul] using hL.const_mul z⟩

/-- **What is seen in the limit.** -/
noncomputable def value (U V : ℝ → J →ₗᵢ[ℂ] J) (u : J) : Seen U V u →ₗ[ℂ] ℂ where
  toFun d := d.2.2.choose
  map_add' d e := tendsto_nhds_unique (d + e).2.2.choose_spec (by simpa only [Submodule.coe_add, view_add] using d.2.2.choose_spec.add e.2.2.choose_spec)
  map_smul' z d := tendsto_nhds_unique (z • d).2.2.choose_spec (by simpa only [Submodule.coe_smul, view_smul] using d.2.2.choose_spec.const_mul z)

omit [CompleteSpace J] in
theorem value_eq {u : J} {d : Seen U V u} {L : ℂ} (h : Tendsto (fun r : ℝ => view U u r d) atBot (𝓝 L)) : value U V u d = L := tendsto_nhds_unique d.2.2.choose_spec h

omit [CompleteSpace J] in
theorem value_lim {u : J} (d : Seen U V u) : Tendsto (fun r : ℝ => view U u r d) atBot (𝓝 (value U V u d)) := d.2.2.choose_spec

omit [CompleteSpace J] in
/-- A change is not seen in the limit. -/
theorem unseen (h : Stretches U V 1) (u : Dom V) (s : ℝ) (x : J) : Tendsto (fun r : ℝ => view U (u : J) r (V s x - x)) atBot (𝓝 0) := fade fun r => bound h u r s x

omit [CompleteSpace J] in
theorem dom_move (m : Motion V) (s : ℝ) {x : J} (hx : x ∈ Dom V) : V s x ∈ Dom V := (move V m.add s ⟨x, hx⟩).2

omit [CompleteSpace J] in
/-- The energy motion keeps the states that can be seen, and does not change what is seen. -/
theorem seen_move (h : Stretches U V 1) (u : Dom V) (s : ℝ) (d : Seen U V (u : J)) : ∃ hd : V s (d : J) ∈ Seen U V (u : J), value U V (u : J) ⟨_, hd⟩ = value U V (u : J) d := by
  have t : Tendsto (fun r : ℝ => view U (u : J) r (V s (d : J))) atBot (𝓝 (value U V (u : J) d)) := by
    have := (unseen h u s d).add (value_lim d)
    simpa only [← view_add, sub_add_cancel, zero_add] using this
  exact ⟨⟨dom_move h.second s d.2.1, _, t⟩, value_eq t⟩

omit [CompleteSpace J] in
/-- The flow keeps the states that can be seen, and multiplies what is seen by the factor. -/
theorem seen_flow (h : Stretches U V 1) (u : J) (t : ℝ) (d : Seen U V u) : ∃ hd : U t (d : J) ∈ Seen U V u, value U V u ⟨_, hd⟩ = (Real.exp (t / 2) : ℝ) * value U V u d := by
  have e : ∀ r : ℝ, view U u r (U t (d : J)) = (Real.exp (t / 2) : ℝ) * view U u (r + t) d := fun r => by
    unfold view
    rw [h.first.add, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  have k : Tendsto (fun r : ℝ => view U u r (U t (d : J))) atBot (𝓝 ((Real.exp (t / 2) : ℝ) * value U V u d)) := by
    simp only [e]
    exact ((value_lim d).comp (tendsto_atBot_add_const_right _ t tendsto_id)).const_mul _
  exact ⟨⟨(flow_gen h t ⟨d, d.2.1⟩).1, _, k⟩, value_eq k⟩

omit [CompleteSpace J] in
/-- States that do not change are not seen, if one looks from a state that has no part that stays the same. -/
theorem seen_still (h : Stretches U V 1) {u : J} (hu : u ∈ (still V)ᗮ) : still V ≤ Seen U V u := fun d hd => by
  have z : ∀ r, ⟪u, U r d⟫_ℂ = 0 := fun r => ((still V).mem_orthogonal' _).mp hu _ fun s => by
    have := h.stretch r (Real.exp (-(1 * r)) * s) d
    rw [one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, hd] at this
    exact this.symm
  refine ⟨?_, 0, by simp [view, z]⟩
  rw [mem_dom, funext hd]
  exact differentiableAt_const _

omit [CompleteSpace J] in
/-- All changes of states with an energy can be seen. -/
theorem seen_change (h : Stretches U V 1) (u : Dom V) (a : ℝ) (z : Dom V) : V a (z : J) - z ∈ Seen U V (u : J) := ⟨(Dom V).sub_mem (dom_move h.second a z.2) z.2, 0, unseen h u a z⟩

/-- Nearly every state can be seen. -/
theorem seen_dense (h : Stretches U V 1) (u : Dom V) (hu : (u : J) ∈ (still V)ᗮ) : Dense (Seen U V (u : J) : Set J) := by
  let F := (Seen U V (u : J)).topologicalClosure
  have cl : IsClosed (F : Set J) := Submodule.isClosed_topologicalClosure _
  have ch : ∀ a z, V a z - z ∈ F := fun a z => by
    refine h.second.all.induction_on (p := fun z => V a z - z ∈ F) z (cl.preimage ((V a).continuous.sub continuous_id)) fun z => ?_
    exact Submodule.le_topologicalClosure _ (seen_change h u a z)
  have big := changed h.second cl ch
  have top : F = ⊤ := by
    have : CompleteSpace F := cl.completeSpace_coe
    refine (Submodule.orthogonal_eq_bot_iff (K := F)).mp ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
    have o : x ∈ (still V)ᗮ := ((still V).mem_orthogonal _).mpr fun w hw => (F.mem_orthogonal _).mp hx _ (Submodule.le_topologicalClosure _ (seen_still h hu hw))
    exact inner_self_eq_zero.mp ((F.mem_orthogonal _).mp hx _ (big o))
  exact dense_iff_closure_eq.mpr ((Submodule.topologicalClosure_coe _).symm.trans (by rw [show (Seen U V (u : J)).topologicalClosure = ⊤ from top]; rfl))

omit [CompleteSpace J] in
/-- What is seen of a state that the energy operator makes, at all times of the flow, can be added up. -/
theorem view_small (h : Stretches U V 1) (x y : Dom V) (q : ℝ) : ‖view U (x : J) q (gen V y)‖ ≤ (‖(x : J)‖ * ‖gen V y‖ + ‖gen V x‖ * ‖(y : J)‖) * Real.exp (-(1 / 2) * |q|) := by
  have K1 : ‖(x : J)‖ * ‖gen V y‖ ≤ ‖(x : J)‖ * ‖gen V y‖ + ‖gen V x‖ * ‖(y : J)‖ := le_add_of_nonneg_right (by positivity)
  have K2 : ‖gen V x‖ * ‖(y : J)‖ ≤ ‖(x : J)‖ * ‖gen V y‖ + ‖gen V x‖ * ‖(y : J)‖ := le_add_of_nonneg_left (by positivity)
  rw [view_norm, mul_comm (_ + _)]
  rcases le_total 0 q with q0 | q0
  · rw [abs_of_nonneg q0, neg_mul]
    exact mul_le_mul_of_nonneg_left (((norm_inner_le_norm _ _).trans (by rw [(U q).norm_map])).trans K1) (Real.exp_pos _).le
  · rw [abs_of_nonpos q0]
    calc _ ≤ Real.exp (-(1 / 2 * q)) * (Real.exp q * (‖(x : J)‖ * ‖gen V y‖ + ‖gen V x‖ * ‖(y : J)‖)) := mul_le_mul_of_nonneg_left ((late h x y q).trans (mul_le_mul_of_nonneg_left K2 (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

omit [CompleteSpace J] in
theorem view_cont (m : Motion U) (u w : J) : Continuous fun q => view U u q w :=
  (Complex.continuous_ofReal.comp (by fun_prop)).mul (continuous_const.inner (m.cont _))

omit [CompleteSpace J] in
theorem view_int (h : Stretches U V 1) (x y : Dom V) : Integrable fun q => view U (x : J) q (gen V y) :=
  ((decay (b := 1 / 2) (by norm_num)).const_mul _).mono' (view_cont h.first _ _).aestronglyMeasurable (Eventually.of_forall (view_small h x y))

omit [CompleteSpace J] in
/-- **There are two states with an energy such that the first sees something of what the energy operator makes from the second**, when all times of the flow are added up. -/
theorem meet (h : Stretches U V 1) {u u₁ : Dom V} (h₁ : (u₁ : J) = gen V u) {a : ℝ} (moves : V a (u : J) ≠ u) : ∃ s : ℝ, ∫ q, view U (V s (u : J)) q (V s (gen V u₁)) ≠ 0 := by
  by_contra n
  push_neg at n
  obtain ⟨K, hK⟩ : ∃ K, K = ‖(u : J)‖ * ‖gen V u₁‖ + ‖gen V u‖ * ‖(u₁ : J)‖ := ⟨_, rfl⟩
  let F : ℝ → ℝ → ℂ := fun s q => view U (V s (u : J)) q (V s (gen V u₁))
  have Fb : ∀ s q, ‖F s q‖ ≤ K * Real.exp (-(1 / 2) * |q|) := fun s q => by
    obtain ⟨hx, gx⟩ := gen_map h.second.add s u
    obtain ⟨hy, gy⟩ := gen_map h.second.add s u₁
    have := view_small h ⟨_, hx⟩ ⟨_, hy⟩ q
    rw [gx, gy] at this
    simp only [LinearIsometry.norm_map] at this
    rw [hK]; exact this
  have Fe : ∀ s q, F s q = (Real.exp (-(1 / 2 * q)) : ℝ) * ⟪(u : J), V ((Real.exp q - 1) * s) (U q (gen V u₁))⟫_ℂ := fun s q => by
    show (Real.exp (-(1 / 2 * q)) : ℝ) * ⟪V s (u : J), U q (V s (gen V u₁))⟫_ℂ = _
    rw [h.stretch, one_mul, h.second.turn, ← h.second.add]; congr 4; ring
  have Fc : Continuous (Function.uncurry F) := by
    have e : Function.uncurry F = fun p : ℝ × ℝ => ((Real.exp (-(1 / 2 * p.2)) : ℝ) : ℂ) * ⟪V (-((Real.exp p.2 - 1) * p.1)) (u : J), U p.2 (gen V u₁)⟫_ℂ := funext fun p => by
      show F p.1 p.2 = _
      rw [Fe, h.second.turn, neg_neg]
    rw [e]
    exact (Complex.continuous_ofReal.comp (by fun_prop)).mul (((h.second.cont _).comp (by fun_prop)).inner ((h.first.cont _).comp continuous_snd))
  let G : ℝ → ℝ → ℝ → ℂ := fun S s q => ((S - s : ℝ) : ℂ) * (F s q + F (-s) q)
  have Gi : ∀ S, Integrable (Function.uncurry (G S)) ((volume.restrict (Set.uIoc 0 S)).prod volume) := fun S => by
    have c : Continuous (Function.uncurry (G S)) := by
      have c₁ : Continuous fun p : ℝ × ℝ => F (-p.1) p.2 := Fc.comp (continuous_fst.neg.prodMk continuous_snd)
      exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul (Fc.add c₁)
    have a : Integrable (fun s : ℝ => |S - s|) (volume.restrict (Set.uIoc 0 S)) := (Continuous.integrableOn_uIcc (by fun_prop)).mono_set Set.uIoc_subset_uIcc
    refine (a.mul_prod ((decay (b := 1 / 2) (by norm_num)).const_mul (2 * K))).mono' c.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    show ‖((S - p.1 : ℝ) : ℂ) * (F p.1 p.2 + F (-p.1) p.2)‖ ≤ |S - p.1| * (2 * K * Real.exp (-(1 / 2) * |p.2|))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith [Fb p.1 p.2, Fb (-p.1) p.2])) (abs_nonneg _)
  let T : ℝ → ℝ → ℂ := fun S q => ∫ s in (0 : ℝ)..S, G S s q
  have Ti : ∀ S, 0 < S → Integrable (T S) := fun S S0 => (Gi S).integral_prod_right.congr (Eventually.of_forall fun q => by
    show ∫ s in Set.uIoc 0 S, G S s q = ∫ s in (0 : ℝ)..S, G S s q
    rw [intervalIntegral.integral_of_le S0.le, Set.uIoc_of_le S0.le])
  have Tz : ∀ S, ∫ q, T S q = 0 := fun S => by
    show ∫ q, ∫ s in (0 : ℝ)..S, G S s q = 0
    rw [← intervalIntegral_integral_swap (f := G S) (Gi S)]
    refine (intervalIntegral.integral_congr fun s _ => ?_).trans intervalIntegral.integral_zero
    show ∫ q, ((S - s : ℝ) : ℂ) * (F s q + F (-s) q) = 0
    have i : ∀ s, Integrable (F s) := fun s => ((decay (b := 1 / 2) (by norm_num)).const_mul K).mono' (view_cont h.first _ _).aestronglyMeasurable (Eventually.of_forall (Fb s))
    rw [integral_const_mul, integral_add (i s) (i (-s)), n s, n (-s), add_zero, mul_zero]
  refine positive h moves (fun S q => (T S q).re) (fun S q => ?_) (fun S S0 => (Ti S S0).re) fun S S0 => ?_
  · have f := fold h h₁ (Real.exp q - 1) q S
    have t : T S q = (Real.exp (-(1 / 2 * q)) : ℝ) * ∫ s in (0 : ℝ)..S, ((S - s : ℝ) : ℂ) * (⟪(u : J), V ((Real.exp q - 1) * s) (U q (gen V u₁))⟫_ℂ + ⟪(u : J), V ((Real.exp q - 1) * -s) (U q (gen V u₁))⟫_ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      show ((S - s : ℝ) : ℂ) * (F s q + F (-s) q) = _
      rw [Fe, Fe]; ring
    show _ * (T S q).re = _
    rw [t, ← f, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_pow, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
  · have := Complex.reCLM.integral_comp_comm (Ti S S0)
    rw [Tz] at this
    exact this

/-- **Something is seen.** Added up with the right factor over all later times of the flow, what the energy operator makes from `y` becomes a state that can be seen all the way down. -/
theorem something (h : Stretches U V 1) (x y : Dom V) (xy : ∫ q, view U (x : J) q (gen V y) ≠ 0) : value U V (x : J) ≠ 0 := fun zero => xy (by
  let H : ℝ → ℂ := fun q => view U (x : J) q (gen V y)
  have Hc : Continuous H := view_cont h.first _ _
  have Hi : Integrable H := view_int h x y
  -- The state that can be seen.
  let F : ℝ → J := fun q => ((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • U q (gen V y)
  have Fc : Continuous F := (Complex.continuous_ofReal.comp (by fun_prop)).smul (h.first.cont _)
  have Fi : IntegrableOn F (Set.Ioi 0) := by
    refine Integrable.mono' (((decay (b := 1 / 2) (by norm_num)).mul_const ‖gen V y‖).integrableOn (s := Set.Ioi 0)) Fc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun q (q0 : 0 < q) => ?_))
    show ‖((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • U q (gen V y)‖ ≤ _
    rw [norm_smul, (U q).norm_map, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, abs_of_pos q0, neg_mul]
  obtain ⟨d, hd⟩ : ∃ d, d = ∫ q in Set.Ioi 0, F q := ⟨_, rfl⟩
  have seen : ∀ r : ℝ, view U (x : J) r d = ∫ q, (Set.Ioi r).indicator H q := fun r => by
    let Φ : J →L[ℂ] ℂ := (innerSL ℂ (x : J)) ∘L (U r).toContinuousLinearMap
    have e : ⟪(x : J), U r d⟫_ℂ = ∫ q in Set.Ioi 0, Φ (F q) := by rw [hd]; exact (Φ.integral_comp_comm Fi).symm
    unfold view
    rw [e, ← integral_const_mul, ← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self (fun q => (Set.Ioi r).indicator H q) r]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    show (Set.Ioi 0).indicator _ q = (Set.Ioi r).indicator H (r + q)
    by_cases q0 : 0 < q
    · rw [Set.indicator_of_mem (show q ∈ Set.Ioi 0 from q0), Set.indicator_of_mem (show r + q ∈ Set.Ioi r from lt_add_of_pos_right r q0)]
      show ((Real.exp (-(1 / 2 * r)) : ℝ) : ℂ) * ⟪(x : J), U r (((Real.exp (-(1 / 2 * q)) : ℝ) : ℂ) • U q (gen V y))⟫_ℂ = ((Real.exp (-(1 / 2 * (r + q))) : ℝ) : ℂ) * ⟪(x : J), U (r + q) (gen V y)⟫_ℂ
      rw [map_smul, inner_smul_right, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← h.first.add]; congr 3; ring
    · rw [Set.indicator_of_notMem (show q ∉ Set.Ioi 0 from q0), Set.indicator_of_notMem (show r + q ∉ Set.Ioi r from fun k => q0 (by simpa using k))]
  have lim : Tendsto (fun r : ℝ => view U (x : J) r d) atBot (𝓝 (∫ q, H q)) := by
    simp only [seen]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖H q‖) (Eventually.of_forall fun r => Hc.aestronglyMeasurable.indicator measurableSet_Ioi) (Eventually.of_forall fun r => Eventually.of_forall fun q => norm_indicator_le_norm_self _ _) Hi.norm (Eventually.of_forall fun q => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot q] with r hr
    rw [Set.indicator_of_mem (show q ∈ Set.Ioi r from hr)]
  -- Its mean over a short time of the energy motion looks the same, and has an energy.
  let e := total V h.second.cont 1 d
  have near : Tendsto (fun r : ℝ => view U (x : J) r (e - d)) atBot (𝓝 0) := by
    refine fade (K := 1 * ‖gen V x‖ * ‖d‖) fun r => ?_
    let Φ : J →L[ℂ] ℂ := (innerSL ℂ (x : J)) ∘L (U r).toContinuousLinearMap
    have i : IntervalIntegrable (fun s => V s d - d) volume 0 1 := ((h.second.cont d).sub continuous_const).intervalIntegrable _ _
    have s : e - d = ∫ s in (0 : ℝ)..1, (V s d - d) := by
      rw [intervalIntegral.integral_sub ((h.second.cont d).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero, one_smul]; rfl
    show ‖Φ (e - d)‖ ≤ _
    rw [s, ← Φ.intervalIntegral_comp_comm i]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun s => Φ (V s d - d)) (C := Real.exp r * (1 * ‖gen V x‖ * ‖d‖)) fun s hs => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      refine (bound h x r s d).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _)) (Real.exp_pos _).le)
      rw [abs_of_pos hs.1]; exact hs.2
    simpa using this
  have lim' : Tendsto (fun r : ℝ => view U (x : J) r e) atBot (𝓝 (∫ q, H q)) := by
    have := near.add lim
    simpa only [← view_add, sub_add_cancel, zero_add] using this
  have v := value_eq (d := (⟨e, smooth h.second.add h.second.cont 1 d, _, lim'⟩ : Seen U V (x : J))) lim'
  rw [zero] at v
  exact v.symm)

/-- There is a state to look from: it has no part that stays the same, and the energy operator can be used on it twice. -/
theorem ready (m : Motion V) (moves : ∃ a z, V a z ≠ z) : ∃ u u₁ : Dom V, (u₁ : J) = gen V u ∧ (u : J) ∈ (still V)ᗮ ∧ ∃ a, V a (u : J) ≠ u := by
  obtain ⟨a, η, hz⟩ := m.moved moves
  obtain ⟨z, e⟩ : ∃ z, z = move V m.add a η - η := ⟨_, rfl⟩
  rw [← e] at hz
  have z0 : (z : J) ≠ 0 := fun k => hz (Subtype.ext k)
  have zo : ∀ w ∈ still V, ⟪w, (z : J)⟫_ℂ = 0 := fun w hw => by
    show ⟪w, ((z : Dom V) : J)⟫_ℂ = 0
    rw [e]
    show ⟪w, V a (η : J) - η⟫_ℂ = 0
    rw [inner_sub_right, sub_eq_zero]
    conv_lhs => rw [← hw a]
    exact (V a).inner_map_map _ _
  obtain ⟨r, hr⟩ := m.mean (z : J) (norm_pos_iff.mpr z0)
  have T0 : total V m.cont r (z : J) ≠ 0 := fun k => by rw [k, smul_zero, dist_zero_right] at hr; exact lt_irrefl _ hr
  have d : HasDerivAt (fun s => V s (total V m.cont r (z : J))) (-Complex.I • Complex.I • (V r (z : J) - z)) 0 := by
    have k : (fun s => V s (total V m.cont r (z : J))) = fun s => (∫ t in (0 : ℝ)..(r + s), V t (z : J)) - ∫ t in (0 : ℝ)..s, V t (z : J) := funext fun s => by
      rw [Solved.moved m.add m.cont, intervalIntegral.integral_interval_sub_left ((m.cont _).intervalIntegrable _ _) ((m.cont _).intervalIntegrable _ _)]
    have d : ∀ b, HasDerivAt (fun b => ∫ t in (0 : ℝ)..b, V t (z : J)) (V b (z : J)) b := fun b => intervalIntegral.integral_hasDerivAt_right ((m.cont _).intervalIntegrable _ _) (m.cont _).aestronglyMeasurable.stronglyMeasurableAtFilter (m.cont _).continuousAt
    rw [k]
    have d₁ : HasDerivAt (fun s => ∫ t in (0 : ℝ)..(r + s), V t (z : J)) (V r (z : J)) 0 := by
      have := (d (r + 0)).scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add r)
      rw [one_smul, add_zero] at this
      exact this
    refine (d₁.sub (d 0)).congr_deriv ?_
    rw [m.none, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  obtain ⟨hu, g⟩ := gen_eq d
  have uo : total V m.cont r (z : J) ∈ (still V)ᗮ := ((still V).mem_orthogonal _).mpr fun w hw => by
    have c := (innerSL ℂ w).intervalIntegral_comp_comm ((m.cont (z : J)).intervalIntegrable (μ := volume) 0 r)
    rw [total_at]
    refine c.symm.trans ((intervalIntegral.integral_congr fun t _ => ?_).trans intervalIntegral.integral_zero)
    show ⟪w, V t (z : J)⟫_ℂ = 0
    rw [← zo w hw]
    conv_lhs => rw [← hw t]
    exact (V t).inner_map_map _ _
  refine ⟨⟨_, hu⟩, ⟨Complex.I • (V r (z : J) - z), (Dom V).smul_mem _ ((Dom V).sub_mem (dom_move m r z.2) z.2)⟩, g.symm, uo, ?_⟩
  by_contra n
  push_neg at n
  exact T0 (inner_self_eq_zero.mp (((still V).mem_orthogonal _).mp uo _ n))

/-! ### Both constraints -/

/-- **A state of the universe that obeys the energy constraint and the constraint of the flow.** It is a linear function `ψ` on states with an energy, and such states are close to every state. The energy motion does not change it, and the flow multiplies it by `exp (l t / 2)`. This is the factor that the theory of constraints asks for if two constraints do not commute in this way. -/
structure Physical (U V : ℝ → J →ₗᵢ[ℂ] J) (l : ℝ) (D : Submodule ℂ J) (ψ : D →ₗ[ℂ] ℂ) : Prop where
  energies : D ≤ Dom V
  dense : Dense (D : Set J)
  some : ψ ≠ 0
  energy : ∀ s (d : D), ∃ hd : V s (d : J) ∈ D, ψ ⟨_, hd⟩ = ψ d
  flow : ∀ t (d : D), ∃ hd : U t (d : J) ∈ D, ψ ⟨_, hd⟩ = (Real.exp (l * t / 2) : ℝ) * ψ d

/-- Almost all questions tell time and law in a state that the energy motion does not change, on a smaller set of states too, if it has all states that never change, and one that is made by a change. -/
theorem tells (m : Motion V) {D : Submodule ℂ J} (le : D ≤ Dom V) (dense : Dense (D : Set J)) (st : still V ≤ D) {x : D} (hx : Away V D.subtypeₗᵢ x) {ψ : D →ₗ[ℂ] ℂ} (ψ0 : ψ ≠ 0) (inv : ∀ s (d : D), ∃ hd : V s (d : J) ∈ D, ψ ⟨_, hd⟩ = ψ d) {S : Type} [Fintype S] (k : S → ℕ) :
    Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells V D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V D.subtypeₗᵢ (q s) (q s')} := by
  have dr : DenseRange D.subtypeₗᵢ := by
    show Dense (Set.range fun d : D => (d : J))
    rw [show Set.range (fun d : D => (d : J)) = (D : Set J) from Subtype.range_coe]; exact dense
  have w : World V D.subtypeₗᵢ (fun s d => ⟨V s (d : J), (inv s d).1⟩) (gen V ∘ₗ Submodule.inclusion le) ψ :=
    { none := m.none, add := m.add, cont := m.cont, energy := fun d => hasDerivAt_gen (Submodule.inclusion le d), stays := fun _ _ => rfl, still := fun s d => (inv s d).2 }
  refine Chance.many w dr ?_ hx k
  by_cases c : Continuous ψ
  · right
    obtain ⟨Ψ, h⟩ := named dr c
    have fix : ∀ t, V t Ψ = Ψ := fun t => by
      refine ext_inner_right ℂ fun y => dr.induction_on (p := fun y => ⟪V t Ψ, y⟫_ℂ = ⟪Ψ, y⟫_ℂ) y (isClosed_eq (by fun_prop) (by fun_prop)) fun d => ?_
      obtain ⟨hd, e⟩ := inv (-t) d
      rw [m.turn, h, ← e, ← h]; rfl
    refine ⟨⟨Ψ, st fix⟩, fun z => ψ0 (LinearMap.ext fun d => ?_), LinearMap.ext fun d => (h d).symm⟩
    have : Ψ = 0 := congrArg Subtype.val z
    rw [← h, this, inner_zero_left]; rfl
  · exact Or.inl c

/-- **One state obeys both constraints, and in it questions tell time.** Let a flow of space stretch the motion that belongs to the energy constraint, at the rate `l`, and let this motion change some state.
    Then there is a set `D` of states with an energy, close to every state, and a state of the universe `ψ` on it that is not zero and obeys the energy constraint and the constraint of the flow, with the factor `exp (l t / 2)`. In every such state almost all questions tell time and law, for ever, and they tell one time.
    Nothing is said about the energy operator but that the flow stretches it. -/
theorem both {l : ℝ} (h : Stretches U V l) (moves : ∃ a z, V a z ≠ z) :
    ∃ D : Submodule ℂ J, (∃ ψ, Physical U V l D ψ) ∧ ∀ ψ, Physical U V l D ψ → ∀ (S : Type) [Fintype S] (k : S → ℕ),
      Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells V D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime V D.subtypeₗᵢ (q s) (q s')} := by
  -- The flow at the rate one.
  let W : ℝ → J →ₗᵢ[ℂ] J := fun t => U (t / l)
  have g : Stretches W V 1 :=
    { first := { none := fun x => by show U (0 / l) x = x; rw [zero_div, h.first.none]
                 add := fun s t x => by show U ((s + t) / l) x = _; rw [add_div, h.first.add]
                 cont := fun x => (h.first.cont x).comp (by fun_prop) }
      second := h.second, rate := one_ne_zero
      stretch := fun t s x => by show U (t / l) (V s x) = _; rw [h.stretch, mul_div_cancel₀ _ h.rate, one_mul] }
  obtain ⟨u, u₁, h₁, uo, a, hu⟩ := ready h.second moves
  obtain ⟨s, hs⟩ := meet g h₁ hu
  obtain ⟨hx, -⟩ := gen_map h.second.add s u
  obtain ⟨hy, gy⟩ := gen_map h.second.add s u₁
  let x : Dom V := ⟨_, hx⟩
  have xo : (x : J) ∈ (still V)ᗮ := ((still V).mem_orthogonal _).mpr fun w hw => by
    show ⟪w, V s (u : J)⟫_ℂ = 0
    conv_lhs => rw [← hw s]
    exact ((V s).inner_map_map _ _).trans (((still V).mem_orthogonal _).mp uo _ hw)
  have v0 := something g x ⟨_, hy⟩ (by rw [gy]; exact hs)
  refine ⟨Seen W V (x : J), ⟨value W V (x : J), ?_⟩, fun ψ p S _ k => ?_⟩
  · refine ⟨fun d hd => hd.1, seen_dense g x xo, v0, fun s d => seen_move g x s d, fun t d => ?_⟩
    obtain ⟨hd, e⟩ := seen_flow g (x : J) (l * t) d
    have k : W (l * t) (d : J) = U t (d : J) := by show U (l * t / l) (d : J) = _; rw [mul_div_cancel_left₀ _ h.rate]
    simp only [k] at hd e
    exact ⟨hd, e⟩
  · obtain ⟨b, z, hz⟩ := h.second.moved moves
    have ne : (⟨V b (z : J) - z, seen_change g x b z⟩ : Seen W V (x : J)) ≠ 0 := fun k => hz (Subtype.ext (congrArg (fun d : Seen W V (x : J) => (d : J)) k))
    exact tells h.second p.energies p.dense (seen_still g xo) (away h ne (a := b) (z := (z : J)) rfl) p.some p.energy k

/-- **The energy constraint for one choice of clocks, together with a flow of space.** In general relativity moving the points of space also moves the clocks, and so the two constraints do not commute. Let the flow multiply the lapse by a number that depends on the time only, and let the constraint change some state. Then one state obeys both, and in every such state almost all questions tell time and law, for ever. Nothing is said about the matter. -/
theorem space {M : Type*} {L : Set (M → ℝ)} {C : (M → ℝ) → ℝ → J →ₗᵢ[ℂ] J} {φ : ℝ → M → M} {w : ℝ → M → ℝ} (c : Everywhere.Constraints L C) (f : Everywhere.Flow L C φ w U) {N : M → ℝ} (hN : N ∈ L) {l : ℝ} (l0 : l ≠ 0) (h : Everywhere.Scales φ w N l) (moves : ∃ a z, C N a z ≠ z) :
    ∃ D : Submodule ℂ J, (∃ ψ, Physical U (C N) l D ψ) ∧ ∀ ψ, Physical U (C N) l D ψ → ∀ (S : Type) [Fintype S] (k : S → ℕ),
      Chance.Sure {q : ∀ s, Fin (k s + 2) → D | (∀ s, Tells (C N) D.subtypeₗᵢ ψ (q s)) ∧ ∀ s s', s ≠ s' → Jointly.OneTime (C N) D.subtypeₗᵢ (q s) (q s')} :=
  both (Everywhere.stretches c f hN l0 h) moves

#print axioms decay
#print axioms wing
#print axioms fold
#print axioms positive
#print axioms meet
#print axioms something
#print axioms seen_dense
#print axioms both
#print axioms space
end Zoom
