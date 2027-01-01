import Pointed

/- **The limit of the determinants.** A weight on the circle is `|exp f|²`, where `f` is given by a power series without constant term. The determinants of its averages rise with the number of rows. This file proves that they have the limit `exp (∑ m |f m|²)`, the strong limit theorem of Szegő. The proof uses only least values: one more row multiplies the determinant by a least value, and the same least value tells how the determinant changes if `exp f` gets the factor `1 - a z`. -/
namespace Szego
open MeasureTheory Filter Topology Least Minors Pointed
open scoped ComplexConjugate Real

/-- The coefficients fall at least like a geometric series. -/
def Fast (β : ℕ → ℂ) : Prop := ∃ C q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k, ‖β k‖ ≤ C * q ^ k

/-- The power series, without a constant term. -/
noncomputable def ser (β : ℕ → ℂ) (z : ℂ) : ℂ := ∑' k, β k * z ^ (k + 1)

theorem raise {C q r : ℝ} (C0 : 0 ≤ C) (q0 : 0 < q) (h : q ≤ r) (k : ℕ) : C * q ^ k ≤ C * r ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0.le h k) C0

theorem front {β : ℕ → ℂ} {C q : ℝ} (h : ∀ k, ‖β k‖ ≤ C * q ^ k) : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)

theorem Fast.add {β γ : ℕ → ℂ} (h : Fast β) (h' : Fast γ) : Fast (β + γ) := by
  obtain ⟨C, q, q0, q1, b⟩ := h
  obtain ⟨C', q', q0', q1', b'⟩ := h'
  refine ⟨C + C', max q q', lt_max_of_lt_left q0, max_lt q1 q1', fun k => (norm_add_le _ _).trans ?_⟩
  rw [add_mul]
  exact add_le_add ((b k).trans (raise (front b) q0 (le_max_left _ _) k)) ((b' k).trans (raise (front b') q0' (le_max_right _ _) k))

theorem Fast.neg {β : ℕ → ℂ} (h : Fast β) : Fast (-β) := by
  obtain ⟨C, q, q0, q1, b⟩ := h
  exact ⟨C, q, q0, q1, fun k => by rw [Pi.neg_apply, norm_neg]; exact b k⟩

theorem Fast.sub {β γ : ℕ → ℂ} (h : Fast β) (h' : Fast γ) : Fast (β - γ) := sub_eq_add_neg β γ ▸ h.add h'.neg

theorem Fast.zero : Fast 0 := ⟨0, 1 / 2, by norm_num, by norm_num, fun k => by simp⟩

theorem Fast.sums {β : ℕ → ℂ} (h : Fast β) {z : ℂ} (hz : ‖z‖ ≤ 1) : Summable fun k => β k * z ^ (k + 1) := by
  obtain ⟨C, q, q0, q1, b⟩ := h
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one q0.le q1).mul_left C) fun k => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans (b k)

theorem ser_add {β γ : ℕ → ℂ} (h : Fast β) (h' : Fast γ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ser (β + γ) z = ser β z + ser γ z := by
  rw [ser, ser, ser, ← (h.sums hz).tsum_add (h'.sums hz)]
  exact tsum_congr fun k => add_mul _ _ _

theorem ser_zero (β : ℕ → ℂ) : ser β 0 = 0 := by simp [ser]

theorem Fast.wide {β : ℕ → ℂ} (h : Fast β) : Wide (ser β) := by
  obtain ⟨C, q, q0, q1, b⟩ := h
  let p := FormalMultilinearSeries.ofScalars ℂ β
  let r : NNReal := ⟨q⁻¹, (inv_pos.mpr q0).le⟩
  have rp : (r : ENNReal) ≤ p.radius := p.le_radius_of_bound C fun n => by
    show ‖FormalMultilinearSeries.ofScalars ℂ β n‖ * (q⁻¹) ^ n ≤ C
    rw [FormalMultilinearSeries.ofScalars_norm]
    refine (mul_le_mul_of_nonneg_right (b n) (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ q0.ne', one_pow, mul_one]
  have r0 : (0 : ENNReal) < r := by
    rw [ENNReal.coe_pos, ← NNReal.coe_pos]
    exact inv_pos.mpr q0
  have d := (p.hasFPowerSeriesOnBall (r0.trans_le rp)).differentiableOn
  refine ⟨q⁻¹, (one_lt_inv₀ q0).mpr q1, ?_⟩
  have e : ser β = fun z => z * p.sum z := funext fun z => by
    rw [ser, FormalMultilinearSeries.sum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    show _ = z * FormalMultilinearSeries.ofScalars ℂ β k fun _ => z
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    ring
  rw [e]
  refine differentiableOn_id.mul (d.mono fun z hz => ?_)
  refine EMetric.ball_subset_ball rp ?_
  rw [Metric.emetric_ball_nnreal]
  exact hz

/-- The function whose square is the weight. -/
noncomputable def lift (β : ℕ → ℂ) (z : ℂ) : ℂ := Complex.exp (ser β z)

theorem Fast.lift {β : ℕ → ℂ} (h : Fast β) : Wide (lift β) := by
  obtain ⟨R, hR, d⟩ := h.wide
  exact ⟨R, hR, d.cexp⟩

theorem Fast.lift_inv {β : ℕ → ℂ} (h : Fast β) : Wide fun z => (Szego.lift β z)⁻¹ := by
  obtain ⟨R, hR, d⟩ := h.wide
  refine ⟨R, hR, d.neg.cexp.congr fun z _ => ?_⟩
  exact (Complex.exp_neg _).symm

theorem lift_zero (β : ℕ → ℂ) : lift β 0 = 1 := by rw [lift, ser_zero, Complex.exp_zero]

/-- The weight. -/
noncomputable def load (β : ℕ → ℂ) (θ : ℝ) : ℝ := ‖lift β (rim θ)‖ ^ 2

theorem Fast.load {β : ℕ → ℂ} (h : Fast β) : Continuous (load β) := (h.lift.good.continuous.norm).pow 2

theorem meet_load (β : ℕ → ℂ) (g : ℂ → ℂ) : meet (load β) g g = ((∫ θ, ‖g (rim θ) * lift β (rim θ)‖ ^ 2 ∂around : ℝ) : ℂ) := by
  rw [meet, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  beta_reduce
  rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq, load, norm_mul, mul_pow, Complex.ofReal_mul]

/-- The power series of the logarithm of `1 - a z`. -/
noncomputable def factor (a : ℂ) (k : ℕ) : ℂ := -(a ^ (k + 1) / (k + 1))

theorem factor_fast {a : ℂ} (ha : ‖a‖ < 1) : Fast (factor a) := by
  let q := max ‖a‖ (1 / 2)
  have q0 : 0 < q := lt_max_of_lt_right (by norm_num)
  have q1 : q < 1 := max_lt ha (by norm_num)
  refine ⟨1, q, q0, q1, fun k => ?_⟩
  rw [factor, norm_neg, norm_div, norm_pow, one_mul]
  have n : (1 : ℝ) ≤ ‖((k : ℂ) + 1)‖ := by
    rw [show ((k : ℂ) + 1) = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  calc ‖a‖ ^ (k + 1) / ‖((k : ℂ) + 1)‖ ≤ ‖a‖ ^ (k + 1) := div_le_self (by positivity) n
    _ ≤ ‖a‖ ^ k := pow_le_pow_of_le_one (norm_nonneg _) ha.le (Nat.le_succ k)
    _ ≤ q ^ k := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) k

/-- The logarithm of `1 - z`. -/
theorem lift_one : ∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (∑' k : ℕ, -(z ^ (k + 1) / (k + 1))) = 1 - z := by
  let β : ℕ → ℂ := fun k => -(1 / (k + 1))
  let p := FormalMultilinearSeries.ofScalars ℂ β
  have rp : ((1 : NNReal) : ENNReal) ≤ p.radius := p.le_radius_of_bound 1 fun n => by
    show ‖FormalMultilinearSeries.ofScalars ℂ β n‖ * 1 ^ n ≤ 1
    rw [FormalMultilinearSeries.ofScalars_norm, one_pow, mul_one, norm_neg, norm_div, norm_one]
    refine div_le_one_of_le₀ ?_ (norm_nonneg _)
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have d := (p.hasFPowerSeriesOnBall ((by simp : (0 : ENNReal) < ((1 : NNReal) : ENNReal)).trans_le rp)).differentiableOn
  have e : ∀ z : ℂ, ∑' k : ℕ, -(z ^ (k + 1) / (k + 1)) = z * p.sum z := fun z => by
    rw [FormalMultilinearSeries.sum, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    show _ = z * FormalMultilinearSeries.ofScalars ℂ β k fun _ => z
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    simp only [β]
    ring
  have df : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (∑' k : ℕ, -(z ^ (k + 1) / (k + 1)))) (Metric.ball 0 1) := by
    simp only [e]
    refine (differentiableOn_id.mul (d.mono fun z hz => EMetric.ball_subset_ball rp ?_)).cexp
    rw [Metric.emetric_ball_nnreal]
    exact hz
  have a1 := df.analyticOnNhd Metric.isOpen_ball
  have a2 : AnalyticOnNhd ℂ (fun z : ℂ => 1 - z) (Metric.ball 0 1) := (((differentiable_const 1).sub differentiable_id).differentiableOn).analyticOnNhd Metric.isOpen_ball
  refine a1.eqOn_of_preconnected_of_frequently_eq a2 (convex_ball _ _).isPreconnected (Metric.mem_ball_self one_pos) ?_
  have t : Tendsto (fun n : ℕ => ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine t.frequently (Frequently.of_forall fun n => ?_)
  let x : ℝ := ((n : ℝ) + 2)⁻¹
  have x0 : 0 < x := by positivity
  have x1 : x < 1 := inv_lt_one_of_one_lt₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have s := (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_pos x0])).neg
  rw [neg_neg] at s
  have s' := Complex.hasSum_ofReal.mpr s
  have v : ∑' k : ℕ, -((x : ℂ) ^ (k + 1) / (k + 1)) = ((Real.log (1 - x) : ℝ) : ℂ) := by
    rw [← s'.tsum_eq]
    exact tsum_congr fun k => by push_cast; rfl
  show Complex.exp (∑' k : ℕ, -((x : ℂ) ^ (k + 1) / (k + 1))) = 1 - (x : ℂ)
  rw [v, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
  push_cast
  rfl

theorem lift_factor {a : ℂ} (ha : ‖a‖ < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) : lift (factor a) z = 1 - a * z := by
  have m : a * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt ha
  rw [← lift_one _ m, lift, ser]
  congr 1
  refine tsum_congr fun k => ?_
  rw [factor, mul_pow]
  ring

theorem lift_add {β γ : ℕ → ℂ} (h : Fast β) (h' : Fast γ) {z : ℂ} (hz : ‖z‖ ≤ 1) : lift (β + γ) z = lift β z * lift γ z := by rw [lift, ser_add h h' hz, Complex.exp_add]; rfl

/-- **The factor `|z - ᾱ|²` in the weight is a factor `1 - a z` in the function.** -/
theorem tilt_load {β : ℕ → ℂ} (h : Fast β) {a : ℂ} (ha : ‖a‖ < 1) : tilt (load β) (conj a) = load (β + factor a) := funext fun θ => by
  have z1 : ‖rim θ‖ = 1 := by rw [rim, norm_circleMap_zero, abs_one]
  have n : ‖rim θ - conj a‖ = ‖1 - a * rim θ‖ := by
    have e : rim θ - conj a = rim θ * conj (1 - a * rim θ) := by
      rw [map_sub, map_mul, map_one]
      linear_combination conj a * rim_conj θ
    rw [e, norm_mul, z1, one_mul, RCLike.norm_conj]
  rw [tilt, load, load, lift_add h (factor_fast ha) z1.le, lift_factor ha z1.le, n, norm_mul, mul_pow]

theorem tilt_none (β : ℕ → ℂ) : tilt (load β) 0 = load β := funext fun θ => by
  rw [tilt, sub_zero, rim, norm_circleMap_zero, abs_one, one_pow, mul_one]

/-- The determinant with `n` rows. -/
noncomputable def size (β : ℕ → ℂ) (n : ℕ) : ℝ := (table (load β) n).det.re

/-- **One row more**, with the size of the factor from below and from above. -/
theorem step {β : ℕ → ℂ} (h : Fast β) {α : ℂ} (hα : ‖α‖ < 1) (n : ℕ) (ne : (table (tilt (load β) α) n).det ≠ 0) :
    ∃ m : ℝ, (1 - ‖α‖ ^ 2) * ‖lift β α‖ ^ 2 ≤ m ∧ (∀ e : Fin n → ℂ, m ≤ ∫ θ, ‖fixed α e (rim θ) * lift β (rim θ)‖ ^ 2 ∂around) ∧
      (table (load β) (n + 1)).det = (table (tilt (load β) α) n).det * m := by
  obtain ⟨d, o, e⟩ := one_more h.load α n ne
  rw [meet_load] at e
  refine ⟨_, ?_, fun f => ?_, e⟩
  · have g : Good (fixed α d) := (Good.const 1).add ((DifferentiableOn.diffContOnCl ((differentiable_id.sub_const α).differentiableOn)).smul (Good.sum fun k _ => (Good.const _).mul ((differentiable_pow (k : ℕ)).diffContOnCl)))
    have b := point_bound hα (g.mul h.lift.good)
    rwa [show fixed α d α = 1 by rw [fixed, sub_self, zero_mul, add_zero], one_mul] at b
  · have l := one_least h.load (fun θ => sq_nonneg _) α o f
    rwa [meet_load, meet_load, Complex.ofReal_re, Complex.ofReal_re] at l

#print axioms raise
#print axioms front
#print axioms Fast.add
#print axioms Fast.neg
#print axioms Fast.sub
#print axioms Fast.zero
#print axioms Fast.sums
#print axioms ser_add
#print axioms ser_zero
#print axioms Fast.wide
#print axioms Fast.lift
#print axioms Fast.lift_inv
#print axioms lift_zero
#print axioms Fast.load
#print axioms meet_load
#print axioms factor_fast
#print axioms lift_one
#print axioms lift_factor
#print axioms lift_add
#print axioms tilt_load
#print axioms tilt_none
#print axioms step
end Szego
