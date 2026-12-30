import Gathered

/- **A curved spacetime from many waves.** Put waves `T^{11}` at a few points that move away in proportion to the scale `c`, and let their number grow in proportion to `c`, too. Look at the metric on the axis at times that are measured in the same scale. Then the entry `M^{11}` becomes sharp, and it is the exponential of a sum of bumps, one for each point. This is the pulse of gravitational waves that Weber and Wheeler found in the classical theory. -/
namespace Weber
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered
open MeasureTheory Filter Topology Set
open scoped ComplexConjugate InnerProductSpace

/-- A power of a number close to one is close to an exponential. -/
theorem pow_close {x : ℂ} (h : ‖x‖ ≤ 1) (n : ℕ) : ‖(1 + x) ^ n - Complex.exp (n * x)‖ ≤ n * ‖x‖ ^ 2 * Real.exp (n * ‖x‖) := by
  have a : ‖1 + x‖ ≤ Real.exp ‖x‖ := (norm_add_le _ _).trans (by rw [norm_one, add_comm]; exact Real.add_one_le_exp _)
  have b : ‖1 + x - Complex.exp x‖ ≤ ‖x‖ ^ 2 := by
    have := Complex.norm_exp_sub_one_sub_id_le h
    rwa [← norm_neg, show -(1 + x - Complex.exp x) = Complex.exp x - 1 - x by ring]
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (1 + x) ^ (n + 1) - Complex.exp (((n + 1 : ℕ) : ℂ) * x) = (1 + x) * ((1 + x) ^ n - Complex.exp (n * x)) + (1 + x - Complex.exp x) * Complex.exp (n * x) := by
      rw [show ((n + 1 : ℕ) : ℂ) * x = x + n * x by push_cast; ring, Complex.exp_add]
      ring
    have c : ‖Complex.exp (n * x)‖ ≤ Real.exp (n * ‖x‖) := (Complex.norm_exp_le_exp_norm _).trans (by rw [norm_mul, Complex.norm_natCast])
    have d : Real.exp (((n + 1 : ℕ) : ℝ) * ‖x‖) = Real.exp ‖x‖ * Real.exp (n * ‖x‖) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [e, d]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have o : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg _)
    calc _ ≤ Real.exp ‖x‖ * (n * ‖x‖ ^ 2 * Real.exp (n * ‖x‖)) + ‖x‖ ^ 2 * Real.exp (n * ‖x‖) := add_le_add (mul_le_mul a ih (norm_nonneg _) (Real.exp_pos _).le) (mul_le_mul b c (norm_nonneg _) (by positivity))
      _ ≤ Real.exp ‖x‖ * (n * ‖x‖ ^ 2 * Real.exp (n * ‖x‖)) + Real.exp ‖x‖ * (‖x‖ ^ 2 * Real.exp (n * ‖x‖)) := by
        have : 0 ≤ ‖x‖ ^ 2 * Real.exp (n * ‖x‖) := by positivity
        nlinarith
      _ = _ := by push_cast; ring

/-- One cluster: about `p.2 * c` waves at the point `p.1`, both measured in the scale `c`. -/
noncomputable def clump (c : ℝ) (p : ℂ × ℝ) : List Right := if h : 1 / 2 < ((c : ℂ) * p.1).re then List.replicate ⌊p.2 * c⌋₊ ⟨c * p.1, h⟩ else []

/-- All waves. -/
noncomputable def waves (c : ℝ) (L : List (ℂ × ℝ)) : List Right := L.flatMap (clump c)

/-- The bumps of all clusters together. -/
noncomputable def rise (L : List (ℂ × ℝ)) (τ : ℝ) : ℝ := (L.map fun p => 2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re).sum

/-- One bump, written out. -/
theorem bump (ξ θ ν τ : ℝ) : 2 * ν * (((ξ + θ * Complex.I : ℂ) + τ * Complex.I)⁻¹).re = 2 * ν * ξ / (ξ ^ 2 + (τ + θ) ^ 2) := by
  rw [Complex.inv_re, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [mul_div_assoc]
  congr 2
  ring

theorem gain_append (r s : List Right) (y : ℂ) : gain (r ++ s) y = gain r y * gain s y := by rw [gain, List.map_append, List.prod_append, gain, gain]

theorem wide {c ξ : ℝ} (hξ : 1 / 2 < c * ξ) (c0 : 0 < c) {z : ℂ} (hz : ξ ≤ z.re) : 1 / 2 < ((c : ℂ) * z).re := by
  rw [Complex.re_ofReal_mul]
  exact hξ.trans_le (mul_le_mul_of_nonneg_left hz c0.le)

theorem waves_far {c ξ : ℝ} (c0 : 0 < c) (L : List (ℂ × ℝ)) (hL : ∀ p ∈ L, ξ ≤ p.1.re) : ∀ z ∈ waves c L, c * ξ ≤ z.1.re := fun z hz => by
  obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hz
  rw [clump] at h
  split_ifs at h with w
  · rw [List.eq_of_mem_replicate h, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (hL p hp) c0.le
  · exact absurd h List.not_mem_nil

theorem waves_length {c : ℝ} (c0 : 0 < c) (L : List (ℂ × ℝ)) (hL : ∀ p ∈ L, 0 ≤ p.2) : ((waves c L).length : ℝ) ≤ (L.map Prod.snd).sum * c := by
  induction L with
  | nil => simp [waves]
  | cons p L ih =>
    have i := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have p0 := hL p List.mem_cons_self
    have one : ((clump c p).length : ℝ) ≤ p.2 * c := by
      rw [clump]
      split_ifs
      · rw [List.length_replicate]
        exact Nat.floor_le (by positivity)
      · rw [List.length_nil, Nat.cast_zero]
        positivity
    rw [waves, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact add_le_add one i

/-- **One cluster gives an exponential** when the scale grows. -/
theorem clump_limit {p : ℂ × ℝ} (p1 : 0 < p.1.re) (p2 : 0 ≤ p.2) (τ : ℝ) : Tendsto (fun c : ℝ => gain (clump c p) (c * τ * Complex.I)) atTop (𝓝 (Complex.exp (p.2 * (p.1 + τ * Complex.I)⁻¹))) := by
  let w : ℂ := p.1 + τ * Complex.I
  have wr : w.re = p.1.re := by simp [w]
  have w0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at wr; linarith
  let g : ℝ → ℂ := fun c => (c * w - 1)⁻¹
  have inv : Tendsto (fun c : ℝ => ((c : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_inv_atTop_zero
    simpa [Function.comp_def] using this
  have cg : Tendsto (fun c : ℝ => (c : ℂ) * g c) atTop (𝓝 w⁻¹) := by
    have t : Tendsto (fun c : ℝ => (w - ((c : ℂ))⁻¹)⁻¹) atTop (𝓝 w⁻¹) := by simpa using (tendsto_const_nhds.sub inv).inv₀ (by rw [sub_zero]; exact w0)
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    show (w - ((c : ℂ))⁻¹)⁻¹ = c * (c * w - 1)⁻¹
    rw [show w - ((c : ℂ))⁻¹ = (c : ℂ)⁻¹ * (c * w - 1) by field_simp, mul_inv, inv_inv]
  have g0 : Tendsto g atTop (𝓝 0) := by
    have := inv.mul cg
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
  have nc : Tendsto (fun c : ℝ => ((⌊p.2 * c⌋₊ : ℝ) : ℂ) * g c) atTop (𝓝 (p.2 * w⁻¹)) := by
    have f := (Complex.continuous_ofReal.tendsto p.2).comp (tendsto_nat_floor_mul_div_atTop p2)
    refine (f.mul cg).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    show (((⌊p.2 * c⌋₊ : ℝ) / c : ℝ) : ℂ) * (c * g c) = _
    push_cast
    field_simp
  have small : Tendsto (fun c : ℝ => (⌊p.2 * c⌋₊ : ℝ) * ‖g c‖ ^ 2 * Real.exp ((⌊p.2 * c⌋₊ : ℝ) * ‖g c‖)) atTop (𝓝 0) := by
    have n := nc.norm
    have m := g0.norm
    rw [norm_zero] at m
    have t := (n.mul m).mul ((Real.continuous_exp.tendsto _).comp n)
    rw [mul_zero, zero_mul] at t
    refine t.congr fun c => ?_
    have : ‖((⌊p.2 * c⌋₊ : ℝ) : ℂ) * g c‖ = (⌊p.2 * c⌋₊ : ℝ) * ‖g c‖ := by rw [norm_mul, Complex.norm_real, Real.norm_natCast]
    simp only [Function.comp_def, this]
    ring
  have lim := (Complex.continuous_exp.tendsto _).comp nc
  have diff : Tendsto (fun c : ℝ => (1 + g c) ^ ⌊p.2 * c⌋₊ - Complex.exp (((⌊p.2 * c⌋₊ : ℝ) : ℂ) * g c)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ small
    have ev : ∀ᶠ c in atTop, ‖g c‖ < 1 := by
      have := g0.norm
      rw [norm_zero] at this
      exact this.eventually_lt_const one_pos
    filter_upwards [ev] with c hc
    simpa using pow_close hc.le ⌊p.2 * c⌋₊
  have total := diff.add lim
  rw [zero_add] at total
  refine total.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (1 / p.1.re)] with c hc hc'
  have big : 1 < c * p.1.re := by rwa [div_lt_iff₀ p1] at hc'
  have h : 1 / 2 < ((c : ℂ) * p.1).re := by rw [Complex.re_ofReal_mul]; linarith
  have ne : (c : ℂ) * w - 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    rw [Complex.sub_re, Complex.re_ofReal_mul, wr, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [clump, dif_pos h, gain, List.map_replicate, List.prod_replicate]
  show (1 + g c) ^ ⌊p.2 * c⌋₊ - Complex.exp (((⌊p.2 * c⌋₊ : ℝ) : ℂ) * g c) + Complex.exp (((⌊p.2 * c⌋₊ : ℝ) : ℂ) * g c) = ((c * τ * Complex.I + c * p.1) / (c * τ * Complex.I + c * p.1 - 1)) ^ ⌊p.2 * c⌋₊
  rw [sub_add_cancel, show (c : ℂ) * τ * Complex.I + c * p.1 = c * w by simp only [w]; ring]
  congr 1
  show 1 + ((c : ℂ) * w - 1)⁻¹ = _
  field_simp
  ring

/-- **All clusters together.** -/
theorem gain_limit (L : List (ℂ × ℝ)) (hL : ∀ p ∈ L, 0 < p.1.re ∧ 0 ≤ p.2) (τ : ℝ) : Tendsto (fun c : ℝ => ‖gain (waves c L) (c * τ * Complex.I)‖ ^ 2) atTop (𝓝 (Real.exp (rise L τ))) := by
  induction L with
  | nil => simp [waves, rise, gain]
  | cons p L ih =>
    have i := ih fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨p1, p2⟩ := hL p List.mem_cons_self
    have o := (clump_limit p1 p2 τ).norm.pow 2
    have e : ‖Complex.exp (p.2 * (p.1 + τ * Complex.I)⁻¹)‖ ^ 2 = Real.exp (2 * p.2 * ((p.1 + τ * Complex.I)⁻¹).re) := by
      rw [Complex.norm_exp, Complex.re_ofReal_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [e] at o
    rw [rise, List.map_cons, List.sum_cons, Real.exp_add]
    refine (o.mul i).congr fun c => ?_
    rw [show waves c (p :: L) = clump c p ++ waves c L from List.flatMap_cons, gain_append, norm_mul, mul_pow]

theorem count_nonneg (L : List (ℂ × ℝ)) (hL : ∀ p ∈ L, 0 ≤ p.2) : 0 ≤ (L.map Prod.snd).sum := List.sum_nonneg fun x hx => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact hL p hp

/-- One bound for all products, whatever the scale is. -/
theorem even_bound (L : List (ℂ × ℝ)) {g c : ℝ} (g0 : 0 < g) (hL : ∀ p ∈ L, 0 ≤ p.2) (hc : 2 / g ≤ c) (c0 : 0 < c) : 0 < c * g - 1 ∧ (1 + (c * g - 1)⁻¹) ^ (waves c L).length ≤ Real.exp (2 * (L.map Prod.snd).sum / g) := by
  have N0 := count_nonneg L hL
  rw [div_le_iff₀ g0] at hc
  have h0 : 0 < c * g - 1 := by linarith
  have h1 : c * g / 2 ≤ c * g - 1 := by linarith
  have i := inv_anti₀ (by positivity) h1
  refine ⟨h0, ?_⟩
  calc (1 + (c * g - 1)⁻¹) ^ (waves c L).length ≤ Real.exp ((c * g - 1)⁻¹) ^ (waves c L).length := pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
    _ = Real.exp ((waves c L).length * (c * g - 1)⁻¹) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      calc ((waves c L).length : ℝ) * (c * g - 1)⁻¹ ≤ ((L.map Prod.snd).sum * c) * (c * g / 2)⁻¹ := mul_le_mul (waves_length c0 L hL) i (inv_nonneg.mpr h0.le) (by positivity)
        _ = _ := by field_simp)

/-- **A curved spacetime comes out sharply.** `L` lists the clusters of waves: the point and the number of waves of each, measured in the scale `c`. The entry `M^{11}` of the metric is averaged over the time `τ`, also measured in this scale, with a weight `f`. For every weight that is smooth in a strip and dies out, the result is the waves themselves with a number in front, up to a rest that goes to zero when the scale grows. The number is the average of the exponential of the bumps. -/
theorem pulse (L : List (ℂ × ℝ)) {ξ δ : ℝ} (d0 : 0 < δ) (dξ : δ < ξ) (hL : ∀ p ∈ L, ξ ≤ p.1.re ∧ 0 ≤ p.2) {f : ℂ → ℂ} {D : ℝ → ℝ} (smooth : DifferentiableOn ℂ f {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ δ}) (Di : Integrable D) (Dz : ∀ s : ℕ → ℝ, (∀ n, |s n| = n) → Tendsto (fun n => D (s n)) atTop (𝓝 0))
    (low : ∀ x y : ℝ, 0 ≤ y → y ≤ δ → ‖f (x + y * Complex.I)‖ ≤ D x) {η : ℝ} (η0 : 0 < η) :
    ∀ᶠ c : ℝ in atTop, ∃ deep : crest (waves c L) ∈ Deep (1 / 2), ∃ Φ : Space, (∀ u : Deep (1 / 2), ⟪into u.1, Φ⟫_ℂ = ∫ τ : ℝ, f τ * metric (c * τ) false false u ⟨crest (waves c L), deep⟩) ∧
      ‖Φ - (∫ τ : ℝ, f τ * (Real.exp (rise L τ) : ℂ)) • into (crest (waves c L))‖ ≤ η * ‖crest (waves c L)‖ := by
  let K := Real.exp (2 * (L.map Prod.snd).sum / (ξ - δ))
  have g0 : 0 < ξ - δ := by linarith
  have hL' : ∀ p ∈ L, 0 ≤ p.2 := fun p hp => (hL p hp).2
  have far : ∀ c : ℝ, 0 < c → ∀ z ∈ waves c L, 1 + c * δ + (c * (ξ - δ) - 1) ≤ z.1.re := fun c c0 z hz => by
    have := waves_far c0 L (fun p hp => (hL p hp).1) z hz
    linarith
  have cf : Continuous fun x : ℝ => f x := by
    have : Continuous fun x : ℝ => f (x + (0 : ℝ) * Complex.I) := smooth.continuousOn.comp_continuous (by fun_prop) fun x => by simp [d0.le]
    simpa using this
  have fD : ∀ x : ℝ, ‖f x‖ ≤ D x := fun x => by simpa using low x 0 le_rfl d0.le
  have small : ∀ c : ℝ, 2 / (ξ - δ) ≤ c → 0 < c → ∀ τ : ℝ, ‖gain (waves c L) (c * τ * Complex.I)‖ ≤ K := fun c hc c0 τ => by
    obtain ⟨h0, -⟩ := even_bound L g0 hL' hc c0
    refine ((gain_smooth h0 _ (far c c0)).2 _ ?_).trans (even_bound L g0 hL' hc c0).2
    rw [turn_re, Complex.ofReal_im, mul_zero, neg_zero]
    linarith [mul_pos c0 d0]
  have numbers : Tendsto (fun c : ℝ => ∫ τ : ℝ, f τ * ((‖gain (waves c L) (c * τ * Complex.I)‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (∫ τ : ℝ, f τ * (Real.exp (rise L τ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun τ => D τ * K ^ 2) ?_ ?_ (Di.mul_const _) (Eventually.of_forall fun τ => ?_)
    · filter_upwards [eventually_ge_atTop (2 / (ξ - δ)), eventually_gt_atTop 0] with c hc c0
      obtain ⟨h0, -⟩ := even_bound L g0 hL' hc c0
      have cg : Continuous fun τ : ℝ => gain (waves c L) (c * τ * Complex.I) := (gain_smooth h0 _ (far c c0)).1.continuousOn.comp_continuous (by fun_prop) fun τ => by
        show -(c * δ) ≤ (c * τ * Complex.I).re
        rw [turn_re, Complex.ofReal_im, mul_zero, neg_zero]
        linarith [mul_pos c0 d0]
      exact (cf.mul (Complex.continuous_ofReal.comp (cg.norm.pow 2))).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2 / (ξ - δ)), eventually_gt_atTop 0] with c hc c0
      refine Eventually.of_forall fun τ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (fD τ) (pow_le_pow_left₀ (norm_nonneg _) (small c hc c0 τ) 2) (by positivity) ((norm_nonneg _).trans (fD τ))
    · exact ((Complex.continuous_ofReal.tendsto _).comp (gain_limit L (fun p hp => ⟨by linarith [(hL p hp).1], (hL p hp).2⟩) τ)).const_mul _
  have root : Tendsto (fun c : ℝ => (∫ x, D x) * (K ^ 2 * (√(2 * (c * δ) - 1))⁻¹)) atTop (𝓝 0) := by
    have t : Tendsto (fun c : ℝ => 2 * (c * δ) - 1) atTop atTop := tendsto_atTop_add_const_right _ _ ((tendsto_id.atTop_mul_const d0).const_mul_atTop two_pos)
    have r : Tendsto Real.sqrt atTop atTop := tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2, fun a h => Real.le_sqrt_of_sq_le h⟩
    simpa using ((tendsto_inv_atTop_zero.comp (r.comp t)).const_mul (K ^ 2)).const_mul (∫ x, D x)
  have near := (numbers.sub_const (∫ τ : ℝ, f τ * (Real.exp (rise L τ) : ℂ))).norm
  rw [sub_self, norm_zero] at near
  filter_upwards [eventually_ge_atTop (2 / (ξ - δ)), eventually_gt_atTop 0, eventually_gt_atTop (1 / δ), root.eventually_lt_const (half_pos η0), near.eventually_lt_const (half_pos η0)] with c hc c0 hδ h1 h2
  obtain ⟨p0, -⟩ := even_bound L g0 hL' hc c0
  have wide : 1 / 2 < c * δ := by
    rw [div_lt_iff₀ d0] at hδ
    linarith
  have far' : ∀ z ∈ waves c L, 3 / 2 < z.1.re := fun z hz => by linarith [far c c0 z hz]
  refine ⟨crest_damped _ far', mist false f c δ (waves c L), mist_sees false c0 d0.le wide p0 (far c c0) far' smooth Di Dz low, ?_⟩
  have s := sharp c0 d0.le wide p0 (far c c0) smooth Di Dz low
  have I0 : 0 ≤ ∫ x, D x := integral_nonneg fun x => (norm_nonneg _).trans (fD x)
  have split : mist false f c δ (waves c L) - (∫ τ : ℝ, f τ * (Real.exp (rise L τ) : ℂ)) • into (crest (waves c L)) = (mist false f c δ (waves c L) - (∫ τ : ℝ, f τ * ((‖gain (waves c L) (c * τ * Complex.I)‖ ^ 2 : ℝ) : ℂ)) • into (crest (waves c L)))
      + ((∫ τ : ℝ, f τ * ((‖gain (waves c L) (c * τ * Complex.I)‖ ^ 2 : ℝ) : ℂ)) - ∫ τ : ℝ, f τ * (Real.exp (rise L τ) : ℂ)) • into (crest (waves c L)) := by module
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, into.norm_map]
  have k : ((1 + (c * (ξ - δ) - 1)⁻¹) ^ (waves c L).length) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) (even_bound L g0 hL' hc c0).2 2
  calc _ ≤ η / 2 * ‖crest (waves c L)‖ + η / 2 * ‖crest (waves c L)‖ := by
        refine add_le_add (s.trans ?_) (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _))
        rw [mul_assoc (∫ x, D x)]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k (by positivity)) (norm_nonneg _)) I0
    _ = _ := by ring

#print axioms pow_close
#print axioms bump
#print axioms gain_append
#print axioms wide
#print axioms waves_far
#print axioms waves_length
#print axioms clump_limit
#print axioms gain_limit
#print axioms count_nonneg
#print axioms even_bound
#print axioms pulse
end Weber
