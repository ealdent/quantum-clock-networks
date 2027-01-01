import Vacuum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- How long something takes need not have a sharp value, even if before and after have one. In empty space with gravitational waves around an axis (`Cylinder`), a clock at rest on the axis runs at the rate `exp (-ψ / 2)`, measured by the time `T` that the geometry shows, and `ψ` is the wave itself. So the logarithm of its rate, averaged over a stretch of time, is one of the questions about the field, and it obeys the laws of such questions.
  Here it is shown for any field that no state answers such a question sharply (`never`), that two of them that disturb each other cannot both be nearly sharp (`both`, `relation`), and what this means for two stretches of time on the axis (`hours`). -/
namespace Unsharp
open Filter Topology Complex MeasureTheory
open scoped InnerProductSpace

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {K : Type*} [AddCommGroup K] [Module ℝ K] {W : K → J ≃ₗᵢ[ℂ] J} {σ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ}

/-- **Two questions that disturb each other are not both nearly sharp.** If the state `x` is nearly unchanged by both of them, up to the phases `a` and `b`, the disturbance has nearly no effect. -/
theorem both (w : Kicks.Weyl W σ) (h k : K) (x : J) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖exp (I * (2 * σ h k : ℝ)) - 1‖ * ‖x‖ ≤ 2 * (‖W h x - a • x‖ + ‖W k x - b • x‖) := by
  have one : ∀ (h k : K) {a b : ℂ}, ‖b‖ = 1 → ‖W h (W k x) - (a * b) • x‖ ≤ ‖W h x - a • x‖ + ‖W k x - b • x‖ := fun h k a b hb => by
    have e : W h (W k x) - (a * b) • x = W h (W k x - b • x) + b • (W h x - a • x) := by
      rw [map_sub, map_smul, smul_sub, smul_smul, mul_comm b a]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [(W h).norm_map, norm_smul, hb, one_mul, add_comm]
  have h₁ := one h k (a := a) hb
  have h₂ := one k h (a := b) ha
  rw [mul_comm b a] at h₂
  have e : (exp (I * (2 * σ h k : ℝ)) - 1) • W k (W h x) = (W h (W k x) - (a * b) • x) - (W k (W h x) - (a * b) • x) := by rw [sub_sub_sub_cancel_right, w.swap h k x, sub_smul, one_smul]
  have h₃ := norm_sub_le (W h (W k x) - (a * b) • x) (W k (W h x) - (a * b) • x)
  rw [← e, norm_smul, (W k).norm_map, (W h).norm_map] at h₃
  linarith

/-- **A weak wave hardly changes a state.** This holds in every state that waves make from the vacuum, and in the limits of such states. -/
theorem steady (w : Kicks.Weyl W σ) {μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {Ω : J} (e : Vacuum.Rest W μ Ω) (k : K) (x : J) : Tendsto (fun t : ℝ => W (t • k) x) (𝓝 0) (𝓝 x) := by
  have unit : ‖Ω‖ ^ 2 = 1 := by
    have := e.mean 0
    rw [w.zero, map_zero, zero_div, neg_zero, Real.exp_zero] at this
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), this]; simp
  have base : Tendsto (fun t : ℝ => W (t • k) Ω) (𝓝 0) (𝓝 Ω) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have sq : ∀ t : ℝ, ‖W (t • k) Ω - Ω‖ = √(2 - 2 * Real.exp (-(t * (t * μ k k) / 2))) := fun t => by
      have h := norm_sub_sq (𝕜 := ℂ) (W (t • k) Ω) Ω
      rw [(W _).norm_map, unit, ← inner_conj_symm, e.mean] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RCLike.re_to_complex, conj_re, ofReal_re] at h
      rw [← Real.sqrt_sq (norm_nonneg _), h]
      congr 1; ring
    simp only [sq]
    have : Continuous fun t : ℝ => √(2 - 2 * Real.exp (-(t * (t * μ k k) / 2))) := by fun_prop
    simpa using this.tendsto 0
  have span : ∀ y ∈ Submodule.span ℂ (Set.range fun h => W h Ω), Tendsto (fun t : ℝ => W (t • k) y) (𝓝 0) (𝓝 y) := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h, rfl⟩ := hy
      have p : Tendsto (fun t : ℝ => exp (I * (2 * σ (t • k) h : ℝ))) (𝓝 0) (𝓝 1) := by
        have : Continuous fun t : ℝ => exp (I * (2 * (t * σ k h) : ℝ)) := by fun_prop
        simpa using this.tendsto 0
      have := p.smul (((W h).continuous.tendsto _).comp base)
      rw [one_smul] at this
      exact this.congr fun t => (w.swap _ _ _).symm
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
    | smul c y _ hy => simpa only [map_smul] using hy.const_smul c
  rw [Metric.tendsto_nhds]
  intro ε ε0
  obtain ⟨y, hy, xy⟩ := Metric.mem_closure_iff.mp (e.all x) (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (span y hy) (ε / 3) (by positivity)] with t ht
  have h₁ := dist_triangle4 (W (t • k) x) (W (t • k) y) y x
  rw [(W _).dist_map, dist_comm y x] at h₁
  linarith

/-- **No state answers such a question sharply.** Let `h` be a question about a field, and `k` one that it disturbs. If a state is changed by all multiples of `h` in its phase only, it is not a state. -/
theorem never (w : Kicks.Weyl W σ) {μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {Ω : J} (e : Vacuum.Rest W μ Ω) {h k : K} (hk : σ h k ≠ 0) {x : J} (sharp : ∀ t : ℝ, ∃ a : ℂ, W (t • h) x = a • x) : x = 0 := by
  by_contra x0
  have lim := (tendsto_iff_norm_sub_tendsto_zero.mp (steady w e k x))
  have low : ∀ t : ℝ, t ≠ 0 → ‖x‖ ≤ ‖W (t • k) x - x‖ := fun t t0 => by
    set r := Real.pi / (2 * (t * σ h k)) with hr
    obtain ⟨a, ha⟩ := sharp r
    have a1 : ‖a‖ = 1 := by
      have := congrArg norm ha
      rw [(W _).norm_map, norm_smul] at this
      exact (mul_right_cancel₀ (norm_ne_zero_iff.mpr x0) ((one_mul _).trans this)).symm
    have h₁ := both w (r • h) (t • k) x a1 (b := 1) norm_one
    have ph : 2 * σ (r • h) (t • k) = Real.pi := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hr]
      field_simp
    rw [ph, mul_comm I, exp_pi_mul_I, ha, sub_self, norm_zero, zero_add, one_smul] at h₁
    norm_num at h₁
    linarith
  have : ‖x‖ ≤ 0 := ge_of_tendsto (lim.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall (s := {0}ᶜ) (a := (0 : ℝ)) low)
  exact x0 (norm_le_zero_iff.mp this)

/-- **The spreads of two such questions cannot both be small.** `u` and `v` are the rates at which `h` and `k` change the state `x`. If the answer to `h` has the mean `a` in this state, its spread is the length of `u - i a x`. -/
theorem relation (w : Kicks.Weyl W σ) (h k : K) {x u v : J} (hu : HasDerivAt (fun t : ℝ => W (t • h) x) u 0) (hv : HasDerivAt (fun t : ℝ => W (t • k) x) v 0) (a b : ℝ) :
    |σ h k| * ‖x‖ ^ 2 ≤ ‖u - (I * a) • x‖ * ‖v - (I * b) • x‖ := by
  have inv : ∀ g (y z : J), ⟪W (-g) y, z⟫_ℂ = ⟪y, W g z⟫_ℂ := fun g y z => by
    rw [← (W g).inner_map_map (W (-g) y), w.add, add_neg_cancel, w.zero, map_neg, w.self, neg_zero, ofReal_zero, mul_zero, exp_zero, one_smul]
  -- the mean of the rate has no real part
  have mean : ∀ {g : K} {r : J}, HasDerivAt (fun t : ℝ => W (t • g) x) r 0 → ⟪x, r⟫_ℂ + ⟪r, x⟫_ℂ = 0 := fun {g r} hr => by
    have h₁ := hr.inner ℂ hr
    simp only [(W _).inner_map_map, zero_smul, w.zero] at h₁
    exact h₁.unique (hasDerivAt_const _ _)
  have quot : ∀ {g : K} {r : J}, HasDerivAt (fun t : ℝ => W (t • g) x) r 0 → Tendsto (fun t : ℝ => t⁻¹ • (W (t • g) x - x)) (𝓝[≠] 0) (𝓝 r) := fun {g r} hr => by
    have := hr.tendsto_slope_zero
    simpa only [zero_add, zero_smul, w.zero] using this
  have quot' : ∀ {g : K} {r : J}, HasDerivAt (fun t : ℝ => W (t • g) x) r 0 → Tendsto (fun t : ℝ => t⁻¹ • (W (-(t • g)) x - x)) (𝓝[≠] 0) (𝓝 (-r)) := fun {g r} hr => by
    have h₁ : HasDerivAt (fun t : ℝ => W ((-t) • g) x) (-r) 0 := by
      have := HasDerivAt.scomp (0 : ℝ) (by rwa [neg_zero]) (hasDerivAt_neg (0 : ℝ))
      rwa [neg_one_smul] at this
    have := h₁.tendsto_slope_zero
    simpa only [zero_add, neg_zero, zero_smul, w.zero, neg_smul] using this
  have key : ⟪v, u⟫_ℂ - ⟪u, v⟫_ℂ = I * (2 * σ h k : ℝ) * (‖x‖ ^ 2 : ℝ) := by
    have h₁ := ((quot' hu).inner (quot hv)).sub ((quot' hv).inner (𝕜 := ℂ) (quot hu))
    have h₂ : Tendsto (fun t : ℝ => (((t * t)⁻¹ : ℝ) • (exp (I * (2 * σ h k : ℝ) * (t * t : ℝ)) - 1)) * ⟪W (-(t • k)) x, W (t • h) x⟫_ℂ) (𝓝[≠] 0) (𝓝 (I * (2 * σ h k : ℝ) * ⟪x, x⟫_ℂ)) := by
      refine Tendsto.mul ?_ ?_
      · have d : HasDerivAt (fun s : ℝ => exp (I * (2 * σ h k : ℝ) * (s : ℂ))) (I * (2 * σ h k : ℝ)) 0 := by
          have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (I * (2 * σ h k : ℝ))).cexp
          simpa using this
        have := d.tendsto_slope_zero
        simp only [zero_add, ofReal_zero, mul_zero, exp_zero] at this
        refine this.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
        · have : Continuous fun t : ℝ => t * t := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t (t0 : t ≠ 0)
          exact mul_self_ne_zero.mpr t0
      · have c₁ := hu.continuousAt.tendsto
        have c₂ : Tendsto (fun t : ℝ => W (-(t • k)) x) (𝓝 0) (𝓝 x) := by
          have := hv.continuousAt.tendsto.comp (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using (continuous_neg (G := ℝ)).tendsto 0)
          simpa only [Function.comp_def, neg_smul, zero_smul, w.zero] using this
        rw [zero_smul, w.zero] at c₁
        exact (c₂.inner c₁).mono_left nhdsWithin_le_nhds
    have h₃ := tendsto_nhds_unique h₁ (h₂.congr' ?_)
    · rw [inner_neg_left, inner_neg_left, inner_self_eq_norm_sq_to_K] at h₃
      rw [show ⟪v, u⟫_ℂ - ⟪u, v⟫_ℂ = -⟪u, v⟫_ℂ - -⟪v, u⟫_ℂ by ring, h₃]
      push_cast; rfl
    · filter_upwards [self_mem_nhdsWithin] with t (t0 : t ≠ 0)
      have f : ⟪W (-(t • h)) x, W (t • k) x⟫_ℂ = exp (I * (2 * σ h k : ℝ) * (t * t : ℝ)) * ⟪W (-(t • k)) x, W (t • h) x⟫_ℂ := by
        rw [inv, inv, w.swap, inner_smul_right]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        congr 2; push_cast; ring
      have p : ∀ g (y : J), ⟪W (-g) x - x, y - x⟫_ℂ = ⟪W (-g) x, y⟫_ℂ - ⟪x, W g x⟫_ℂ - ⟪x, y⟫_ℂ + ⟪x, x⟫_ℂ := fun g y => by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inv g x x]; ring
      simp only [← coe_smul, inner_smul_left, inner_smul_right, p, f, smul_eq_mul, conj_ofReal]
      push_cast
      field_simp
      ring
  have shifted : ⟪v - (I * b) • x, u - (I * a) • x⟫_ℂ - ⟪u - (I * a) • x, v - (I * b) • x⟫_ℂ = I * (2 * σ h k : ℝ) * (‖x‖ ^ 2 : ℝ) := by
    rw [← key]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_mul, conj_I, conj_ofReal]
    linear_combination (-(I * a)) * mean hv + (I * b) * mean hu
  have h₁ := congrArg norm shifted
  rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two, abs_of_nonneg (sq_nonneg ‖x‖)] at h₁
  have h₂ := norm_sub_le ⟪v - (I * b) • x, u - (I * a) • x⟫_ℂ ⟪u - (I * a) • x, v - (I * b) • x⟫_ℂ
  have h₃ := norm_inner_le_norm (𝕜 := ℂ) (v - (I * b) • x) (u - (I * a) • x)
  have h₄ := norm_inner_le_norm (𝕜 := ℂ) (u - (I * a) • x) (v - (I * b) • x)
  rw [h₁] at h₂
  nlinarith

/-- **An hour and a later hour cannot both have a sharp length.** `g₁` is a weight on the times between `a` and `b`, and `g₂` a weight on the times between `c` and `d`, which come later. The question `h` asks for the logarithm of the rate of a clock on the axis, averaged with `g₁`, and `k` for the same with `g₂`. By the laws of the wave on the axis they disturb each other by the amount `link`, in units in which the speed of light, Planck's constant and eight times the constant of gravity are one. Then the product of the two spreads is at least one over eight times the time from the start of the first stretch to the end of the second one. -/
theorem hours (w : Kicks.Weyl W σ) {h k : K} {g₁ g₂ : ℝ → ℝ} (c₁ : Continuous g₁) (c₂ : Continuous g₂) (p₁ : ∀ s, 0 ≤ g₁ s) (p₂ : ∀ t, 0 ≤ g₂ t) {a b c d : ℝ} (ab : a ≤ b) (bc : b < c) (cd : c ≤ d)
    (n₁ : ∫ s in a..b, g₁ s = 1) (n₂ : ∫ t in c..d, g₂ t = 1) (link : |σ h k| = 1 / 8 * ∫ s in a..b, ∫ t in c..d, g₁ s * g₂ t / (t - s))
    {x u v : J} (hu : HasDerivAt (fun t : ℝ => W (t • h) x) u 0) (hv : HasDerivAt (fun t : ℝ => W (t • k) x) v 0) (α β : ℝ) :
    1 / (8 * (d - a)) * ‖x‖ ^ 2 ≤ ‖u - (I * α) • x‖ * ‖v - (I * β) • x‖ := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (relation w h k hu hv α β)
  have da : 0 < d - a := by linarith
  have m0 : ∀ s t : ℝ, 0 < max (t - s) (c - b) := fun s t => lt_max_of_lt_right (by linarith)
  have cont : Continuous fun q : ℝ × ℝ => g₁ q.1 * g₂ q.2 * (max (q.2 - q.1) (c - b))⁻¹ := by
    refine ((c₁.comp continuous_fst).mul (c₂.comp continuous_snd)).mul (Continuous.inv₀ (by fun_prop) fun q => (m0 q.1 q.2).ne')
  have outer : Continuous fun s => ∫ t in c..d, g₁ s * g₂ t * (max (t - s) (c - b))⁻¹ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s t => g₁ s * g₂ t * (max (t - s) (c - b))⁻¹) cont c d
  have same : ∫ s in a..b, ∫ t in c..d, g₁ s * g₂ t / (t - s) = ∫ s in a..b, ∫ t in c..d, g₁ s * g₂ t * (max (t - s) (c - b))⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs => intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le ab] at hs
    rw [Set.uIcc_of_le cd] at ht
    show g₁ s * g₂ t / (t - s) = g₁ s * g₂ t * (max (t - s) (c - b))⁻¹
    rw [max_eq_left (by linarith [hs.2, ht.1]), div_eq_mul_inv]
  have low : ∀ s ∈ Set.Icc a b, g₁ s * (d - a)⁻¹ ≤ ∫ t in c..d, g₁ s * g₂ t * (max (t - s) (c - b))⁻¹ := fun s hs => by
    have e : g₁ s * (d - a)⁻¹ = ∫ t in c..d, g₁ s * (d - a)⁻¹ * g₂ t := by rw [intervalIntegral.integral_const_mul, n₂, mul_one]
    rw [e]
    refine intervalIntegral.integral_mono_on cd ((continuous_const.mul c₂).intervalIntegrable _ _) ((cont.comp (Continuous.prodMk_right s)).intervalIntegrable _ _) fun t ht => ?_
    have : (d - a)⁻¹ ≤ (max (t - s) (c - b))⁻¹ := inv_anti₀ (m0 s t) (max_le (by linarith [hs.1, ht.2]) (by linarith))
    calc g₁ s * (d - a)⁻¹ * g₂ t = g₁ s * g₂ t * (d - a)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (mul_nonneg (p₁ s) (p₂ t))
  have all := intervalIntegral.integral_mono_on (μ := volume) ab ((c₁.mul continuous_const).intervalIntegrable _ _) (outer.intervalIntegrable _ _) low
  rw [intervalIntegral.integral_mul_const, n₁, one_mul] at all
  rw [link, same]
  calc 1 / (8 * (d - a)) = 1 / 8 * (d - a)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left all (by norm_num)

#print axioms both
#print axioms steady
#print axioms never
#print axioms relation
#print axioms hours
end Unsharp
