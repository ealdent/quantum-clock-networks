import Wholestory
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.Spectrum

/- **States that contain a history, with a relative error of at most `C / √K`.**

`Anytime.any_time` bounds the error by the neighbours of the answer and by the weight of the state near the history. `Anygoes.any_time_part` makes this a relative error, if both are at most a number times the answer at the start. It was not shown that this holds for any state. Here it is shown.

**What is proved.** Take states that are bounded near the history by a number that does not depend on `K`. Let them be a quick wave near the start of the history, with a phase that has the slope and the bend of the packet (`Quick`), and with a content `f` that is not small. Then the answer at the start is not zero, it has the direction of `f` up to a phase and `C / √K`, and the neighbours and the weight are at most `C` times this answer at every moment (`contained_core`). No equation is used for this. If the states also obey the equation without time near the history, the answer follows Schrödinger's equation with the relative error `C / √K` (`Tells`). This is shown for a smooth law (`contained`), for the usual equation on an open set (`contained_usual`), and for one equation at each of finitely many places with any smooth lapses (`contained_places`). In the last case Hamilton's function of every place is at most `C / √K` along the whole history.

A wave `a exp (i K σ) f` with a smooth phase `σ` and smooth `a` and `f`, up to an error of the order `1 / √K`, is a quick wave in this sense, and its slope and its bend are those of `σ` (`quick_wave`).

There are such states. `example_places` has a heavy variable and an equation for each place, with a flat metric, a constant potential and constant energies of the content, and gives the solutions. `example_one` has one heavy variable, any self-adjoint energy and any content in finitely many dimensions, and no other condition.

**What this does not show.** It is not shown that the equations of relativity have such states. This has to be shown for each equation. For arbitrarily large `K` it can only be true along histories on which Hamilton's function of every place is zero. The phase of the state has to fit the packet to the second order at the start. A state with several quick waves of the same size at the same place is not treated. The states have to be bounded in the whole tube, so no caustic may lie in it at which the state grows with `K`. No values are given for `K₀` and `C`. They depend on the history, on its length, on the packet and on the radius `R`. -/
namespace Contained
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Manyheavy Movingwave Goodwave Manyorders Historywave Everyhistory Anylaw Anyhistory Anyevolution Anypart Anygoes Anylapse Strongweak

/-! ### Part A. Adding up bells -/

variable {ι : Type*} [Fintype ι]

/-- A function that falls off like `exp (-‖x‖)` can be added up over the whole space. -/
theorem falls : Integrable fun x : ι → ℝ => Real.exp (-‖x‖) := by
  have cf : Continuous fun x : ι → ℝ => Real.exp (-‖x‖) := by fun_prop
  refine ⟨cf.aestronglyMeasurable, ?_⟩
  set N := Module.finrank ℝ (ι → ℝ)
  set v : ENNReal := volume (Metric.closedBall (0 : ι → ℝ) 1)
  have v0 : v ≠ ⊤ := measure_closedBall_lt_top.ne
  have s : Summable fun k : ℕ => ((k : ℝ) + 1) ^ N * Real.exp (-k) := by
    have r : ‖Real.exp (-1)‖ < 1 := by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact (Real.exp_lt_exp.mpr (by norm_num)).trans_eq Real.exp_zero
    have := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one N r)
    refine (this.mul_left (Real.exp 1)).congr fun k => ?_
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    push_cast
    congr 2
    ring
  have le : ∀ x : ι → ℝ, ‖Real.exp (-‖x‖)‖ₑ ≤ ∑' k : ℕ, (Metric.closedBall (0 : ι → ℝ) (k + 1)).indicator (fun _ => ENNReal.ofReal (Real.exp (-k))) x := fun x => by
    refine le_trans ?_ (ENNReal.le_tsum ⌊‖x‖⌋₊)
    rw [indicator_of_mem (by rw [mem_closedBall_zero_iff]; exact (Nat.lt_floor_add_one _).le), Real.enorm_eq_ofReal (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (Nat.floor_le (norm_nonneg x))))
  refine (lintegral_mono le).trans_lt ?_
  rw [lintegral_tsum fun k => (measurable_const.indicator Metric.isClosed_closedBall.measurableSet).aemeasurable]
  have e : ∀ k : ℕ, ∫⁻ x : ι → ℝ, (Metric.closedBall (0 : ι → ℝ) (k + 1)).indicator (fun _ => ENNReal.ofReal (Real.exp (-k))) x = ENNReal.ofReal (((k : ℝ) + 1) ^ N * Real.exp (-k)) * v := fun k => by
    rw [lintegral_indicator_const Metric.isClosed_closedBall.measurableSet, Measure.addHaar_closedBall' _ _ (by positivity), ENNReal.ofReal_mul (by positivity)]
    ring
  simp only [e]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top s.tsum_ofReal_lt_top v0.lt_top

theorem far_cont : Continuous (far : (ι → ℝ) → ℝ) := by unfold far; fun_prop

theorem far_smul (a : ℝ) (x : ι → ℝ) : far (a • x) = a ^ 2 * far x := by
  simp only [far, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem root_smul {a : ℝ} (a0 : 0 ≤ a) (x : ι → ℝ) : √(far (a • x)) = a * √(far x) := by
  rw [far_smul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq a0]

/-- A power of the distance against the bell `exp (-ν r²)` is at most a number times `exp (-r)`. -/
theorem bell_le (m : ℕ) {ν : ℝ} (ν0 : 0 < ν) {r : ℝ} (r0 : 0 ≤ r) : (1 + r) ^ m * Real.exp (-(ν * r ^ 2)) ≤ m.factorial * Real.exp (1 + 1 / ν) * Real.exp (-r) := by
  have a := Real.pow_div_factorial_le_exp (1 + r) (by linarith) m
  rw [div_le_iff₀ (by positivity)] at a
  have b : 1 + r + -(ν * r ^ 2) ≤ 1 + 1 / ν + -r := by
    have : 2 * r ≤ 1 / ν + ν * r ^ 2 := by
      have e : 1 / ν + ν * r ^ 2 - 2 * r = ν * (r - 1 / ν) ^ 2 := by field_simp; ring
      nlinarith [mul_nonneg ν0.le (sq_nonneg (r - 1 / ν))]
    linarith
  calc _ ≤ Real.exp (1 + r) * m.factorial * Real.exp (-(ν * r ^ 2)) := mul_le_mul_of_nonneg_right a (Real.exp_pos _).le
    _ = m.factorial * Real.exp (1 + r + -(ν * r ^ 2)) := by rw [Real.exp_add (1 + r)]; ring
    _ ≤ m.factorial * Real.exp (1 + 1 / ν + -r) := by gcongr
    _ = _ := by rw [Real.exp_add (1 + 1 / ν)]; ring

/-- The bell times a power of the distance can be added up over the whole space. -/
theorem bell (m : ℕ) {ν : ℝ} (ν0 : 0 < ν) : Integrable fun x : ι → ℝ => (1 + √(far x)) ^ m * Real.exp (-(ν * far x)) := by
  have c := far_cont (ι := ι)
  refine (falls.const_mul (m.factorial * Real.exp (1 + 1 / ν))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have := bell_le m ν0 (Real.sqrt_nonneg (far x))
  rw [Real.sq_sqrt (far_nonneg x)] at this
  refine this.trans ?_
  have := norm_le_far x
  gcongr

/-- **Scaling.** A function of `√K x` adds up to `1 / √K ^ N` times what the function itself does, with `N` the number of variables. -/
theorem scaled {K : ℝ} (K0 : 0 < K) {g : (ι → ℝ) → ℝ} (mg : StronglyMeasurable g) : ∫ x, g (√K • x) = (√K ^ Fintype.card ι)⁻¹ * ∫ x, g x := by
  have rK := Real.sqrt_pos.mpr K0
  have h := Measure.map_addHaar_smul (volume : Measure (ι → ℝ)) rK.ne'
  rw [← integral_map (φ := fun x : ι → ℝ => √K • x) (by fun_prop) mg.aestronglyMeasurable, h, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (by positivity), Module.finrank_fintype_fun_eq_card, smul_eq_mul]

/-- **The bell of a packet** adds up to at most a number times `1 / √K ^ N`. -/
theorem bells (m : ℕ) {ν : ℝ} {K : ℝ} (K0 : 0 < K) (z : ι → ℝ) :
    ∫ q : ι → ℝ, (1 + √K * √(far (q - z))) ^ m * Real.exp (-(ν * (K * far (q - z)))) = (√K ^ Fintype.card ι)⁻¹ * ∫ x : ι → ℝ, (1 + √(far x)) ^ m * Real.exp (-(ν * far x)) := by
  have c := far_cont (ι := ι)
  have e : ∀ x : ι → ℝ, (1 + √K * √(far x)) ^ m * Real.exp (-(ν * (K * far x))) = (fun x : ι → ℝ => (1 + √(far x)) ^ m * Real.exp (-(ν * far x))) (√K • x) := fun x => by
    beta_reduce
    rw [root_smul (Real.sqrt_nonneg K), far_smul, Real.sq_sqrt K0.le]
  rw [integral_sub_right_eq_self (fun x : ι → ℝ => (1 + √K * √(far x)) ^ m * Real.exp (-(ν * (K * far x)))) z, ← scaled K0 (by apply Continuous.stronglyMeasurable; fun_prop)]
  exact integral_congr_ae (.of_forall e)

theorem bells_int (m : ℕ) {ν : ℝ} (ν0 : 0 < ν) {K : ℝ} (K0 : 0 < K) (z : ι → ℝ) :
    Integrable fun q : ι → ℝ => (1 + √K * √(far (q - z))) ^ m * Real.exp (-(ν * (K * far (q - z)))) := by
  have rK := Real.sqrt_pos.mpr K0
  have b := (bell (ι := ι) m ν0).smul_measure (c := ENNReal.ofReal |(√K ^ Module.finrank ℝ (ι → ℝ))⁻¹|) ENNReal.ofReal_ne_top
  rw [← Measure.map_addHaar_smul (volume : Measure (ι → ℝ)) rK.ne'] at b
  have e := (b.comp_measurable (by fun_prop)).comp_sub_right z
  refine e.congr (.of_forall fun q => ?_)
  simp only [Function.comp]
  rw [root_smul (Real.sqrt_nonneg K), far_smul, Real.sq_sqrt K0.le]

/-! ### Part B. The answer at the start -/

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **Near the place `z` the state is a quick wave.** Its phase is `K` times a real number `θ`, a slope `p` and half a bend `S`, and its content is `f`. What is left is at most `A₁ (1 / √K + |x| + K |x| ^ 3)` at the distance `x`, up to the distance `R`. -/
def Quick (K R A₁ : ℝ) (z p : ι → ℝ) (S : ι → ι → ℝ) (θ : ℝ) (f : W) (Ψ : (ι → ℝ) → W) : Prop :=
  ∀ x, far x ≤ R ^ 2 → ‖Ψ (z + x) - Complex.exp (Complex.I * (K * (θ + ∑ i, p i * x i + 1 / 2 * ∑ i, x i * ∑ j, S i j * x j) : ℝ)) • f‖ ≤ A₁ * (1 / √K + √(far x) + K * √(far x) ^ 3)

/-- The phases of the packet and of the quick wave cancel. The sharpness of the packet is left. -/
theorem phases (K R : ℝ) (c : ℂ) (A θ : ℝ) (p : ι → ℝ) (M : ι → ι → ℂ) (x : ι → ℝ) :
    wave K R c A p (fun i j => (starRingEnd ℂ) (M i j)) x * Complex.exp (Complex.I * (K * (θ + ∑ i, p i * x i + 1 / 2 * ∑ i, x i * ∑ j, (M i j).re * x j) : ℝ))
      = c * Complex.exp (Complex.I * (K * (θ - A) : ℝ)) * ((Real.exp (-(K / 2 * hold M x)) * cut R (far x) : ℝ) : ℂ) := by
  have b : ∑ i, (x i : ℂ) * bend (fun i j => (starRingEnd ℂ) (M i j)) x i = ((∑ i, x i * ∑ j, (M i j).re * x j : ℝ) : ℂ) - Complex.I * (hold M x : ℂ) := by
    simp only [bend, hold, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : (starRingEnd ℂ) (M i j) = ((M i j).re : ℂ) - (M i j).im * Complex.I := by
      apply Complex.ext <;> simp
    rw [this]
    ring
  rw [wave, phase, b]
  have e : Complex.exp (-(Complex.I * K * (A + ∑ i, (p i : ℂ) * x i + 1 / 2 * (((∑ i, x i * ∑ j, (M i j).re * x j : ℝ) : ℂ) - Complex.I * (hold M x : ℂ))))) * Complex.exp (Complex.I * (K * (θ + ∑ i, p i * x i + 1 / 2 * ∑ i, x i * ∑ j, (M i j).re * x j) : ℝ))
      = Complex.exp (Complex.I * (K * (θ - A) : ℝ)) * Complex.exp (-(K / 2 * hold M x) : ℝ) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (1 / 2 * K * hold M x : ℂ) * Complex.I_sq
  have r : ((Real.exp (-(K / 2 * hold M x)) * cut R (far x) : ℝ) : ℂ) = Complex.exp (-(K / 2 * hold M x) : ℝ) * (cut R (far x) : ℂ) := by push_cast; rfl
  rw [r]
  linear_combination c * (cut R (far x) : ℂ) * e

theorem hold_cont (M : ι → ι → ℂ) : Continuous (hold M) := by unfold hold; fun_prop

theorem hold_smul (M : ι → ι → ℂ) (a : ℝ) (x : ι → ℝ) : hold M (a • x) = a ^ 2 * hold M x := by
  simp only [hold, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem cut_nonneg (R r : ℝ) : 0 ≤ cut R r := by unfold Movingwave.cut; positivity

/-- What the packet lets through: the sum of its size over all places. -/
noncomputable def mass (K R : ℝ) (M : ι → ι → ℂ) : ℝ := ∫ x : ι → ℝ, Real.exp (-(K / 2 * hold M x)) * cut R (far x)

theorem mass_int {R : ℝ} (R0 : 0 < R) (K : ℝ) (M : ι → ι → ℂ) : Integrable fun x : ι → ℝ => Real.exp (-(K / 2 * hold M x)) * cut R (far x) := by
  have a := hold_cont M
  have b := (cut_cont R).comp (far_cont (ι := ι))
  refine ((by fun_prop : Continuous fun x : ι → ℝ => Real.exp (-(K / 2 * hold M x))).mul b).integrable_of_hasCompactSupport (.intro (isCompact_closedBall (0 : ι → ℝ) |R|) fun x hx => ?_)
  have := ball_far R 0 hx
  rw [sub_zero] at this
  simp [(cut_far R0 this.le).1]

/-- **The packet lets through at least a number times `1 / √K ^ N`.** -/
theorem mass_low {R : ℝ} (R0 : 0 < R) (M : ι → ι → ℂ) : ∃ j, 0 < j ∧ ∀ K, 1 ≤ K → 2 * Fintype.card ι / R ^ 2 ≤ K → (√K ^ Fintype.card ι)⁻¹ * j ≤ mass K R M := by
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ι → ℝ) 1).exists_bound_of_continuousOn (hold_cont M).continuousOn
  refine ⟨volume.real (Metric.closedBall (0 : ι → ℝ) 1) * Real.exp (-(b / 2)), mul_pos ?_ (Real.exp_pos _), fun K K1 hK => ?_⟩
  · exact ENNReal.toReal_pos (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
  have K0 : 0 < K := by linarith
  have m : MeasurableSet (Metric.closedBall (0 : ι → ℝ) 1) := Metric.isClosed_closedBall.measurableSet
  have g : StronglyMeasurable ((Metric.closedBall (0 : ι → ℝ) 1).indicator fun _ => Real.exp (-(b / 2))) := stronglyMeasurable_const.indicator m
  have e : ∫ x, (Metric.closedBall (0 : ι → ℝ) 1).indicator (fun _ => Real.exp (-(b / 2))) x = volume.real (Metric.closedBall (0 : ι → ℝ) 1) * Real.exp (-(b / 2)) := by rw [integral_indicator_const _ m, smul_eq_mul]
  rw [← e, ← scaled K0 g, mass]
  refine integral_mono_of_nonneg (.of_forall fun x => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (mass_int R0 K M) (.of_forall fun x => ?_)
  beta_reduce
  by_cases h : √K • x ∈ Metric.closedBall (0 : ι → ℝ) 1
  · rw [indicator_of_mem h]
    have u := hb _ h
    rw [hold_smul, Real.sq_sqrt K0.le] at u
    have f : far (√K • x) ≤ Fintype.card ι := by
      have : ∀ i ∈ Finset.univ, (√K • x) i ^ 2 ≤ 1 := fun i _ => by
        have := (norm_le_pi_norm (√K • x) i).trans (mem_closedBall_zero_iff.mp h)
        rw [Real.norm_eq_abs] at this
        exact (sq_le_one_iff_abs_le_one _).mpr this
      simpa [far] using Finset.sum_le_card_nsmul _ _ _ this
    rw [far_smul, Real.sq_sqrt K0.le] at f
    have f' : far x ≤ R ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)] at hK
      refine le_of_mul_le_mul_left (a := 2 * K) ?_ (by positivity)
      nlinarith
    rw [(cut_near R0 f').1, mul_one]
    have := (abs_le.mp u).2
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [indicator_of_notMem h]
    exact mul_nonneg (Real.exp_pos _).le (cut_nonneg _ _)

/-- The packet at the distance `x` is at most the bell. -/
theorem wave_le {K : ℝ} (K0 : 0 ≤ K) (R : ℝ) (c : ℂ) (A : ℝ) (p : ι → ℝ) {M : ι → ι → ℂ} {μ : ℝ} {x : ι → ℝ} (held : μ * far x ≤ hold M x) :
    ‖wave K R c A p (fun i j => (starRingEnd ℂ) (M i j)) x‖ ≤ ‖c‖ * Real.exp (-(μ / 2 * (K * far x))) := by
  rw [wave, norm_mul, norm_mul, exp_norm, grip_hold, Complex.norm_real, Real.norm_eq_abs]
  have a := (cut_le R (far x)).1
  have b : Real.exp (-(K / 2 * hold M x)) ≤ Real.exp (-(μ / 2 * (K * far x))) := Real.exp_le_exp.mpr (by nlinarith)
  calc _ ≤ ‖c‖ * (Real.exp (-(μ / 2 * (K * far x))) * 1) := by gcongr
    _ = _ := by rw [mul_one]

/-- **The answer at the start is the content of the quick wave**, up to a number and an error that is smaller by `1 / √K`. -/
theorem told_near [CompleteSpace W] {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) :
    ∃ E, 0 ≤ E ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ A₁ θ f, Quick K R A₁ (q₀ 0) (p 0) (fun i j => (M 0 i j).re) θ f Ψ →
      ‖told K R q₀ p M c A Ψ 0 - ((starRingEnd ℂ) (c 0) * Complex.exp (Complex.I * (K * (θ - A 0) : ℝ)) * (mass K R (M 0) : ℂ)) • f‖ ≤ ‖c 0‖ * A₁ * E * (√K ^ Fintype.card ι)⁻¹ / √K := by
  obtain ⟨μ, μ0, hμ⟩ := held
  have hμ : ∀ x : ι → ℝ, μ * far x ≤ hold (M 0) x := hμ 0 ⟨le_rfl, T0⟩
  refine ⟨∫ x : ι → ℝ, (1 + √(far x)) ^ 3 * Real.exp (-(μ / 2 * far x)), integral_nonneg fun x => by positivity, fun K K1 Ψ cΨ A₁ θ f quick => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  set N : ι → ι → ℂ := fun i j => (starRingEnd ℂ) (M 0 i j) with hN
  set w : (ι → ℝ) → ℂ := wave K R ((starRingEnd ℂ) (c 0)) (A 0) (p 0) N with hw
  have e₁ : told K R q₀ p M c A Ψ 0 = ∫ x, w x • Ψ (q₀ 0 + x) := by
    rw [told, ← integral_add_left_eq_self _ (q₀ 0)]
    refine integral_congr_ae (.of_forall fun x => ?_)
    beta_reduce
    rw [mirror, add_sub_cancel_left]
  have cw : Continuous w := by
    have := (packet_cont K R q₀ p M c A 0).comp (continuous_const.add continuous_id : Continuous fun x => q₀ 0 + x)
    refine this.congr fun x => ?_
    simp only [Function.comp, mirror, add_sub_cancel_left]
    rfl
  have zw : ∀ x ∉ Metric.closedBall (0 : ι → ℝ) |R|, w x = 0 := fun x hx => by
    have := ball_far R 0 hx
    rw [sub_zero] at this
    rw [hw, wave, (cut_far R0 this.le).1]
    simp
  have i₁ : Integrable fun x => w x • Ψ (q₀ 0 + x) := (cw.smul (cΨ.comp (by fun_prop))).integrable_of_hasCompactSupport (.intro (isCompact_closedBall (0 : ι → ℝ) |R|) fun x hx => by simp [zw x hx])
  have e₂ : ((starRingEnd ℂ) (c 0) * Complex.exp (Complex.I * (K * (θ - A 0) : ℝ)) * (mass K R (M 0) : ℂ)) • f = ∫ x, (w x * Complex.exp (Complex.I * (K * (θ + ∑ i, p 0 i * x i + 1 / 2 * ∑ i, x i * ∑ j, (M 0 i j).re * x j) : ℝ))) • f := by
    simp only [hw, hN, phases]
    rw [integral_smul_const, integral_const_mul, integral_complex_ofReal, mass]
  have i₂ : Integrable fun x : ι → ℝ => (w x * Complex.exp (Complex.I * (K * (θ + ∑ i, p 0 i * x i + 1 / 2 * ∑ i, x i * ∑ j, (M 0 i j).re * x j) : ℝ))) • f := by
    simp only [hw, hN, phases]
    exact ((mass_int R0 K (M 0)).ofReal.const_mul _).smul_const f
  rw [e₁, e₂, ← integral_sub i₁ i₂]
  have b := bells 3 (ν := μ / 2) K0 (0 : ι → ℝ)
  have bi := bells_int 3 (half_pos μ0) K0 (0 : ι → ℝ)
  simp only [sub_zero] at b bi
  refine (norm_integral_le_of_norm_le (bi.const_mul (‖c 0‖ * A₁ / √K)) (.of_forall fun x => ?_)).trans_eq ?_
  · rw [mul_smul, ← smul_sub, norm_smul]
    have r0 := Real.sqrt_nonneg (far x)
    have A0 : 0 ≤ A₁ := by
      have := (norm_nonneg _).trans (quick 0 (by simp [far]; positivity))
      have z : far (0 : ι → ℝ) = 0 := by simp [far]
      rw [z, Real.sqrt_zero] at this
      refine nonneg_of_mul_nonneg_left this ?_
      norm_num
      exact K0
    rcases le_or_gt (far x) (R ^ 2) with h | h
    · have q := quick x h
      have u := wave_le K0.le R ((starRingEnd ℂ) (c 0)) (A 0) (p 0) (hμ x)
      rw [RCLike.norm_conj] at u
      have v : 1 / √K + √(far x) + K * √(far x) ^ 3 ≤ 1 / √K * (1 + √K * √(far x)) ^ 3 := by
        have e : 1 / √K * (1 + √K * √(far x)) ^ 3 = 1 / √K + 3 * √(far x) + 3 * √K * √(far x) ^ 2 + √K ^ 2 * √(far x) ^ 3 := by field_simp; ring
        rw [e, Real.sq_sqrt K0.le]
        have : 0 ≤ √K * √(far x) ^ 2 := by positivity
        nlinarith
      calc _ ≤ (‖c 0‖ * Real.exp (-(μ / 2 * (K * far x)))) * (A₁ * (1 / √K * (1 + √K * √(far x)) ^ 3)) := mul_le_mul u (q.trans (by gcongr)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hw, wave, (cut_far R0 h.le).1]
      simp only [Complex.ofReal_zero, mul_zero, norm_zero, zero_mul]
      positivity
  · rw [integral_const_mul, b]
    ring

/-! ### Part C. The answer, its neighbours and the weight -/

omit [InnerProductSpace ℂ W] in
/-- **The weight of a bounded state near the history** is at most a number times `1 / √K ^ N`, at every moment. -/
theorem weight_le {T R : ℝ} {q₀ : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} (held : Held T M) (cc : ContinuousOn c (Icc 0 T)) :
    ∃ G, 0 ≤ G ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ A₀, 0 ≤ A₀ → (∀ q ∈ tube T R q₀, ‖Ψ q‖ ≤ A₀) → ∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ G * A₀ * (√K ^ Fintype.card ι)⁻¹ := by
  obtain ⟨μ, μ0, hμ⟩ := held
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn cc
  have I0 : 0 ≤ ∫ x : ι → ℝ, (1 + √(far x)) ^ 0 * Real.exp (-(μ / 4 * far x)) := integral_nonneg fun x => by positivity
  refine ⟨|b| * ∫ x : ι → ℝ, (1 + √(far x)) ^ 0 * Real.exp (-(μ / 4 * far x)), by positivity, fun K K1 Ψ cΨ A₀ A0 bound s hs => ?_⟩
  have K0 : 0 < K := by linarith
  have bi := (bells_int 0 (ν := μ / 4) (by positivity) K0 (q₀ s)).const_mul (|b| * A₀)
  have cf : Continuous fun q : ι → ℝ => far (q - q₀ s) := far_cont.comp (by fun_prop)
  have m : MeasurableSet {q : ι → ℝ | far (q - q₀ s) ≤ R ^ 2} := (isClosed_le cf continuous_const).measurableSet
  calc weight K R q₀ M c Ψ s ≤ ∫ q in {q | far (q - q₀ s) ≤ R ^ 2}, |b| * A₀ * ((1 + √K * √(far (q - q₀ s))) ^ 0 * Real.exp (-(μ / 4 * (K * far (q - q₀ s))))) := by
        refine integral_mono_of_nonneg (.of_forall fun q => by positivity) bi.integrableOn (ae_restrict_of_forall_mem m fun q hq => ?_)
        have h : μ * far (q - q₀ s) ≤ hold (M s) (q - q₀ s) := hμ s hs _
        have e : Real.exp (-(K / 4 * hold (M s) (q - q₀ s))) ≤ Real.exp (-(μ / 4 * (K * far (q - q₀ s)))) := Real.exp_le_exp.mpr (by nlinarith)
        have b' := (hb s hs).trans (le_abs_self b)
        have a' := bound q (in_tube hs hq)
        beta_reduce
        calc _ ≤ |b| * Real.exp (-(μ / 4 * (K * far (q - q₀ s)))) * A₀ := by gcongr
          _ = _ := by rw [pow_zero]; ring
    _ ≤ ∫ q, |b| * A₀ * ((1 + √K * √(far (q - q₀ s))) ^ 0 * Real.exp (-(μ / 4 * (K * far (q - q₀ s))))) := setIntegral_le_integral bi (.of_forall fun q => by positivity)
    _ = _ := by rw [integral_const_mul, bells 0 K0 (q₀ s)]; ring

/-- One number for the neighbours with at most `m` distances. -/
theorem besides_le (m : ℕ) {T R : ℝ} (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) :
    ∃ C, 0 ≤ C ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ m → ‖beside K R q₀ p M c A Ψ s l‖ ≤ C * weight K R q₀ M c Ψ s := by
  choose C C0 h using fun m => beside_le (W := W) m R0 (q₀ := q₀) (p := p) (c := c) (A := A) held
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg fun j _ => C0 j, fun K K1 Ψ cΨ s hs l hl => (h _ K K1 Ψ cΨ s hs l rfl).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => C0 j) (Finset.mem_range.mpr (by omega))) (weight_nonneg K R q₀ M c Ψ s)

/-- **The state contains the history at the start.** The answer at the start is not zero. Its neighbours with at most `m` distances and the weight of the state near the history are at most `C` times this answer, at every moment. Its direction is that of `f` up to a phase and an error `C / √K`. -/
structure Starts (m : ℕ) (T R K C : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (f : W) (Ψ : (ι → ℝ) → W) : Prop where
  some : told K R q₀ p M c A Ψ 0 ≠ 0
  beside : ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ m → ‖beside K R q₀ p M c A Ψ s l‖ ≤ C * ‖told K R q₀ p M c A Ψ 0‖
  weight : ∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ C * ‖told K R q₀ p M c A Ψ 0‖
  content : ∃ u : ℂ, ‖u‖ = 1 ∧ ‖(‖told K R q₀ p M c A Ψ 0‖⁻¹ : ℂ) • told K R q₀ p M c A Ψ 0 - u • (‖f‖⁻¹ : ℂ) • f‖ ≤ C / √K

/-- From the distance to a multiple of `f` to the distance of the directions. -/
theorem content_near {x f : W} {z : ℂ} {d : ℝ} (z0 : z ≠ 0) (f0 : f ≠ 0) (h : ‖x - z • f‖ ≤ d) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ‖(‖x‖⁻¹ : ℂ) • x - u • (‖f‖⁻¹ : ℂ) • f‖ ≤ 2 * (d / (‖z‖ * ‖f‖)) := by
  have nz := norm_pos_iff.mpr z0
  have nf := norm_pos_iff.mpr f0
  refine ⟨(‖z‖⁻¹ : ℂ) * z, by rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ nz.ne'], ?_⟩
  have e : ((‖z‖⁻¹ : ℂ) * z) • (‖f‖⁻¹ : ℂ) • f = (‖z • f‖⁻¹ : ℂ) • z • f := by
    rw [smul_smul, smul_smul, norm_smul]
    congr 1
    push_cast
    rw [mul_inv]
    ring
  rw [e]
  refine (directions x (z • f) (smul_ne_zero z0 f0)).trans ?_
  rw [norm_smul]
  gcongr

/-- **A quick wave that fits the packet makes the answer as large as its neighbours and as the weight.** This is about the packet and the state alone, and no equation is used. -/
theorem contained_core [CompleteSpace W] (m : ℕ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) (cc : ContinuousOn c (Icc 0 T)) (c0 : c 0 ≠ 0) (A₀ A₁ : ℝ) {a : ℝ} (a0 : 0 < a) :
    ∃ K₀ C, 1 ≤ K₀ ∧ 0 ≤ C ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → (∀ q ∈ tube T R q₀, ‖Ψ q‖ ≤ A₀) → ∀ θ f, a ≤ ‖f‖ → Quick K R A₁ (q₀ 0) (p 0) (fun i j => (M 0 i j).re) θ f Ψ →
      Starts m T R K C q₀ p M c A f Ψ := by
  obtain ⟨E, E0, hE⟩ := told_near (W := W) (q₀ := q₀) (p := p) (c := c) (A := A) T0 R0 held
  obtain ⟨j, j0, hj⟩ := mass_low R0 (M 0)
  obtain ⟨G, G0, hG⟩ := weight_le (W := W) (R := R) (q₀ := q₀) held cc
  obtain ⟨B, B0, hB⟩ := besides_le (W := W) m R0 (q₀ := q₀) (p := p) (c := c) (A := A) held
  have n0 := norm_pos_iff.mpr c0
  set g := 2 * G * |A₀| / (‖c 0‖ * j * a) with hg
  set d := 2 * (|A₁| * E / (j * a)) with hd
  have g0 : 0 ≤ g := by positivity
  have d0 : 0 ≤ d := by positivity
  refine ⟨1 + 2 * Fintype.card ι / R ^ 2 + d ^ 2, g + B * g + d, by have : 0 ≤ 2 * Fintype.card ι / R ^ 2 := (by positivity); nlinarith [sq_nonneg d], by positivity, fun K hK Ψ cΨ bound θ f fa quick => ?_⟩
  have r0 : 0 ≤ 2 * Fintype.card ι / R ^ 2 := by positivity
  have K1 : 1 ≤ K := by nlinarith [sq_nonneg d]
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have hd' : d ≤ √K := Real.le_sqrt_of_sq_le (by linarith)
  set κ := (√K ^ Fintype.card ι)⁻¹ with hκ
  have κ0 : 0 < κ := by positivity
  have low := hj K K1 (by nlinarith [sq_nonneg d])
  have near := hE K K1 Ψ cΨ A₁ θ f quick
  set J := mass K R (M 0)
  have J0 : 0 < J := (by positivity : 0 < κ * j).trans_le low
  have f0 : 0 < ‖f‖ := a0.trans_le fa
  set z := (starRingEnd ℂ) (c 0) * Complex.exp (Complex.I * (K * (θ - A 0) : ℝ)) * (J : ℂ) with hz
  have nz : ‖z‖ = ‖c 0‖ * J := by
    rw [hz, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg J0.le, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have size : ‖c 0‖ * (κ * j) * a ≤ ‖z‖ * ‖f‖ := by rw [nz]; gcongr
  have near' : ‖told K R q₀ p M c A Ψ 0 - z • f‖ ≤ ‖c 0‖ * (κ * j) * a * (d / 2 / √K) := by
    refine near.trans ?_
    have : ‖c 0‖ * (κ * j) * a * (d / 2 / √K) = ‖c 0‖ * |A₁| * E * κ / √K := by rw [hd]; field_simp
    rw [this]
    gcongr
    exact le_abs_self A₁
  have half : d / 2 / √K ≤ 1 / 2 := by rw [div_le_iff₀ rK]; linarith
  have big : ‖c 0‖ * (κ * j) * a / 2 ≤ ‖told K R q₀ p M c A Ψ 0‖ := by
    have t := norm_sub_norm_le (z • f) (told K R q₀ p M c A Ψ 0)
    rw [norm_sub_rev, norm_smul] at t
    have u := near'.trans (mul_le_mul_of_nonneg_left half (by positivity))
    linarith
  have t0 : 0 < ‖told K R q₀ p M c A Ψ 0‖ := lt_of_lt_of_le (by positivity) big
  have w : ∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ g * ‖told K R q₀ p M c A Ψ 0‖ := fun s hs => by
    refine (hG K K1 Ψ cΨ |A₀| (abs_nonneg _) (fun q hq => (bound q hq).trans (le_abs_self _)) s hs).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left big g0)
    rw [hg, ← hκ]
    clear_value κ
    field_simp
  have Bg := mul_nonneg B0 g0
  clear_value g d κ z J
  refine ⟨norm_pos_iff.mp t0, fun s hs l hl => (hB K K1 Ψ cΨ s hs l hl).trans ?_, fun s hs => (w s hs).trans ?_, ?_⟩
  · calc _ ≤ B * (g * ‖told K R q₀ p M c A Ψ 0‖) := mul_le_mul_of_nonneg_left (w s hs) B0
      _ = B * g * ‖told K R q₀ p M c A Ψ 0‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) t0.le
  · exact mul_le_mul_of_nonneg_right (by linarith) t0.le
  · obtain ⟨u, u1, hu⟩ := content_near (norm_pos_iff.mp (by rw [nz]; positivity)) (norm_pos_iff.mp f0) near'
    refine ⟨u, u1, hu.trans ?_⟩
    calc _ ≤ 2 * (‖z‖ * ‖f‖ * (d / 2 / √K) / (‖z‖ * ‖f‖)) := by gcongr
      _ = d / √K := by rw [mul_div_cancel_left₀ _ (by rw [nz]; positivity)]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) rK.le

/-! ### Part D. The three equations -/

/-- `φ` solves Schrödinger's equation with the energy `H s` at the moment `s`, and starts with `x`. -/
structure Runs (T : ℝ) (H : ℝ → W →L[ℂ] W) (x : W) (φ : ℝ → W) : Prop where
  cont : ContinuousOn φ (Icc 0 T)
  moves : ∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • H s (φ s))) s
  start : φ 0 = x

/-- Schrödinger's equation has a solution with any start. -/
theorem runs_exist [CompleteSpace W] {T : ℝ} (T0 : 0 ≤ T) {H : ℝ → W →L[ℂ] W} (cH : ContinuousOn H (Icc 0 T)) (x : W) : ∃ φ, Runs T H x φ := by
  have c : Continuous (IccExtend T0 ((Icc 0 T).restrict H)) := (continuousOn_iff_continuous_restrict.mp cH).Icc_extend'
  obtain ⟨φ, φ0, d⟩ := Solve.exists_start (A := fun s => (-(Complex.I • IccExtend T0 ((Icc 0 T).restrict H) s)).restrictScalars ℝ) (fun u => by
    show Continuous fun s => -(Complex.I • IccExtend T0 ((Icc 0 T).restrict H) s u)
    fun_prop) x
  refine ⟨φ, fun s _ => (d s).continuousAt.continuousWithinAt, fun s hs => (d s).congr_deriv ?_, φ0⟩
  show -(Complex.I • IccExtend T0 ((Icc 0 T).restrict H) s (φ s)) = _
  rw [IccExtend_of_mem T0 _ (Ioo_subset_Icc_self hs)]
  rfl

/-- **The state contains the history.** To `Starts` two things are added. Schrödinger's equation with the energy `H` has a solution that starts with the answer. The answer follows every such solution with the error `C / √K`, measured by its own size (`Anygoes.Follows`). -/
structure Tells (m : ℕ) (T R K C : ℝ) (q₀ p : ℝ → ι → ℝ) (M : ℝ → ι → ι → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (H : ℝ → W →L[ℂ] W) (f : W) (Ψ : (ι → ℝ) → W) : Prop extends Starts m T R K C q₀ p M c A f Ψ where
  solution : ∃ φ, Runs T H (told K R q₀ p M c A Ψ 0) φ
  follows : ∀ φ, Runs T H (told K R q₀ p M c A Ψ 0) φ → Follows T (C / √K) (told K R q₀ p M c A Ψ) φ

theorem Starts.mono {m : ℕ} {T R K C C' : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} {f : W} {Ψ : (ι → ℝ) → W} (h : Starts m T R K C q₀ p M c A f Ψ) (le : C ≤ C') : Starts m T R K C' q₀ p M c A f Ψ where
  some := h.some
  beside s hs l hl := (h.beside s hs l hl).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  weight s hs := (h.weight s hs).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  content := h.content.imp fun _ hu => ⟨hu.1, hu.2.trans (div_le_div_of_nonneg_right le (Real.sqrt_nonneg K))⟩

/-- The two parts of the error together. -/
theorem two_parts {K D C x : ℝ} (K1 : 1 ≤ K) (D0 : 0 ≤ D) (C0 : 0 ≤ C) (x0 : 0 ≤ x) (n : ℕ) : D / √K * (C * x) + D / √K ^ (n + 1) * (C * x) ≤ 2 * D * C / √K * x := by
  have s1 : 1 ≤ √K := Real.one_le_sqrt.mpr K1
  have : D / √K ^ (n + 1) ≤ D / √K := div_le_div_of_nonneg_left D0 (by linarith) (le_self_pow₀ s1 (by omega))
  calc _ ≤ D / √K * (C * x) + D / √K * (C * x) := by gcongr
    _ = _ := by ring

/-- From the start, and the error of `Anytime.any_time`, to the whole history. -/
theorem tells [CompleteSpace W] {n : ℕ} {T R K C D : ℝ} (T0 : 0 ≤ T) (K1 : 1 ≤ K) (C0 : 0 ≤ C) (D0 : 0 ≤ D) {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} {H : ℝ → W →L[ℂ] W}
    (cH : ContinuousOn H (Icc 0 T)) (self : ∀ s ∈ Icc 0 T, ∀ x y, ⟪H s x, y⟫_ℂ = ⟪x, H s y⟫_ℂ) {f : W} {Ψ : (ι → ℝ) → W} (h : Starts (n + 2) T R K C q₀ p M c A f Ψ)
    (main : ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      ∀ φ, Runs T H (told K R q₀ p M c A Ψ 0) φ → ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ D / √K * B + D / √K ^ (n + 1) * w) :
    Tells (n + 2) T R K (C + 2 * D * C) q₀ p M c A H f Ψ where
  toStarts := h.mono (by nlinarith [mul_nonneg D0 C0])
  solution := runs_exist T0 cH _
  follows φ r := follows self r.cont r.moves r.start h.some fun t ht => by
    refine ((main _ (by positivity) h.beside _ h.weight φ r t ht).trans (two_parts K1 D0 C0 (norm_nonneg _) n)).trans ?_
    gcongr
    linarith

/-- A larger bound holds too. -/
theorem follows_mono {T ε ε' : ℝ} {x φ : ℝ → W} (h : Follows T ε x φ) (le : ε ≤ ε') : Follows T ε' x φ := fun t ht => by
  obtain ⟨a, b, c, d⟩ := h t ht
  exact ⟨a.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _)), b, c.trans le, d.trans (by linarith)⟩

/-- The energy of all places together is self-adjoint where the energies of the places are. -/
theorem places_self {X : Type*} [Fintype X] {h : X → W →L[ℂ] W} (self : ∀ x u v, ⟪h x u, v⟫_ℂ = ⟪u, h x v⟫_ℂ) (N : X → ℝ) (u v : W) : ⟪(∑ x, N x • h x) u, v⟫_ℂ = ⟪u, (∑ x, N x • h x) v⟫_ℂ :=
  Wholestory.sum_self self N u v

section
variable [DecidableEq ι]

/-- The number in the packet is continuous along the history. -/
theorem number_cont {L : Law ι W} {T : ℝ} {q₀ p : ℝ → ι → ℝ} {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) : ContinuousOn c (Icc 0 T) := fun s hs => (g.number s hs).continuousAt.continuousWithinAt

/-- **A state that contains a history tells time along it.** Take a smooth law with a self-adjoint energy, a history that obeys Hamilton's equations, and a packet along it with a number that is not zero at the start. Take states that obey the equation without time near the history. They are at most `A₀` there, and near the start place they are a quick wave that fits the packet (`Quick`): the slope of its phase is the momentum of the history, and the bend is the real part of the width of the packet. The content `f` of the quick wave is at least `a > 0`.

Then there are `K₀` and `C` such that for every `K ≥ K₀` and every such state the history is contained in the state (`Tells`): the answer at the start is not zero, it has the direction of `f`, its neighbours and the weight are at most `C` times this answer, and the answer follows Schrödinger's equation with the relative error `C / √K`. `K₀` and `C` depend on the law, the history, the packet, `R`, `A₀`, `A₁` and `a`, and not on the state, on `f`, on `θ` or on `K`. -/
theorem contained [CompleteSpace W] (n : ℕ) {L : Law ι W} (o : L.Smooth n) (self : ∀ q x y, ⟪L.energy q x, y⟫_ℂ = ⟪x, L.energy q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R)
    {q₀ p : ℝ → ι → ℝ} (y : Motion L T q₀ p) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes L T q₀ p M c A) (c0 : c 0 ≠ 0) (A₀ A₁ : ℝ) {a : ℝ} (a0 : 0 < a) :
    ∃ K₀ C, 1 ≤ K₀ ∧ 0 ≤ C ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (ι → ℝ) → W, Continuous Ψ → Obeys L K (tube T R q₀) Ψ → (∀ q ∈ tube T R q₀, ‖Ψ q‖ ≤ A₀) →
      ∀ θ f, a ≤ ‖f‖ → Quick K R A₁ (q₀ 0) (p 0) (fun i j => (M 0 i j).re) θ f Ψ → Tells (n + 2) T R K C q₀ p M c A (fun s => L.energy (q₀ s)) f Ψ := by
  obtain ⟨K₀, C, K₀1, C0, core⟩ := contained_core (W := W) (n + 2) T0 R0 (q₀ := q₀) (p := p) (A := A) g.held (number_cont g) c0 A₀ A₁ a0
  obtain ⟨D, D0, main⟩ := Anytime.any_time n o self T0 R0 y g
  refine ⟨K₀, C + 2 * D * C, K₀1, by positivity, fun K hK Ψ cΨ so bound θ f fa quick => ?_⟩
  have K1 := K₀1.trans hK
  exact tells T0 K1 C0 D0 (o.energy.continuous.comp_continuousOn y.cont) (fun s _ => self _) (core K hK Ψ cΨ bound θ f fa quick)
    fun B B0 hB w hw φ r => main K K1 Ψ cΨ so B B0 hB w hw φ r.cont r.moves r.start

omit [DecidableEq ι] in
/-- `contained_core` for a state that is continuous only on an open set around the history. -/
theorem contained_core_on [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) (m : ℕ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (cq : ContinuousOn q₀ (Icc 0 T)) (inside : tube T R q₀ ⊆ U) {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (held : Held T M) (cc : ContinuousOn c (Icc 0 T)) (c0 : c 0 ≠ 0) (A₀ A₁ : ℝ) {a : ℝ} (a0 : 0 < a) :
    ∃ K₀ C, 1 ≤ K₀ ∧ 0 ≤ C ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → (∀ q ∈ tube T R q₀, ‖Ψ q‖ ≤ A₀) → ∀ θ f, a ≤ ‖f‖ → Quick K R A₁ (q₀ 0) (p 0) (fun i j => (M 0 i j).re) θ f Ψ →
      Starts m T R K C q₀ p M c A f Ψ := by
  obtain ⟨K₀, C, K₀1, C0, core⟩ := contained_core (W := W) m T0 R0 (q₀ := q₀) (p := p) (A := A) held cc c0 A₀ A₁ a0
  refine ⟨K₀, C, K₀1, C0, fun K hK Ψ cΨ bound θ f fa quick => ?_⟩
  obtain ⟨Ψ', sΨ', same⟩ := extend (m := 0) Uo (Historywave.tube (R := R) cq) inside (contDiffOn_zero.mpr cΨ)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, T0⟩
  have near : ∀ x, far x ≤ R ^ 2 → Ψ' (q₀ 0 + x) = Ψ (q₀ 0 + x) := fun x hx => same _ (in_tube h0 (by rwa [add_sub_cancel_left]))
  have z := fun s (hs : s ∈ Icc 0 T) => seen_same (p := p) (M := M) (c := c) (A := A) R0 K same hs
  have h := core K hK Ψ' sΨ'.continuous (fun q hq => by rw [same q hq]; exact bound q hq) θ f fa fun x hx => by rw [near x hx]; exact quick x hx
  refine ⟨by rw [← (z 0 h0).1]; exact h.some, fun s hs l hl => ?_, fun s hs => ?_, by rw [← (z 0 h0).1]; exact h.content⟩
  · rw [← (z s hs).2.1, ← (z 0 h0).1]; exact h.beside s hs l hl
  · rw [← (z s hs).2.2, ← (z 0 h0).1]; exact h.weight s hs

/-- **The same for the usual equation on an open set** `U`, as in `Anygoes.usual_time_part`. The state solves the usual equation on `U`, and nothing is assumed outside `U`. -/
theorem contained_usual [CompleteSpace W] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {G : (ι → ℝ) → ι → ι → ℝ} {b a : (ι → ℝ) → ι → ℝ} {r d V : (ι → ℝ) → ℝ} {h : (ι → ℝ) → W →L[ℂ] W} (fine : Fine U n G b a r d V h)
    (self : ∀ q ∈ U, ∀ x y, ⟪h q x, y⟫_ℂ = ⟪x, h q y⟫_ℂ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (weak G b a r d V h) T q₀ p) (inside : tube T R q₀ ⊆ U)
    {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (weak G b a r d V h) T q₀ p M c A) (c0 : c 0 ≠ 0) (A₀ A₁ : ℝ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₀ C, 1 ≤ K₀ ∧ 0 ≤ C ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, Solves U K G b a r d V h Ψ Ψ₁ Ψ₂ → (∀ q ∈ tube T R q₀, ‖Ψ q‖ ≤ A₀) →
      ∀ θ f, ε ≤ ‖f‖ → Quick K R A₁ (q₀ 0) (p 0) (fun i j => (M 0 i j).re) θ f Ψ → Tells (n + 2) T R K C q₀ p M c A (fun s => h (q₀ s)) f Ψ := by
  obtain ⟨K₀, C, K₀1, C0, core⟩ := contained_core_on (W := W) Uo (n + 2) T0 R0 (p := p) (A := A) y.cont inside g.held (number_cont g) c0 A₀ A₁ ε0
  obtain ⟨D, D0, main⟩ := usual_any Uo fine self T0 R0 y inside g
  refine ⟨K₀, C + 2 * D * C, K₀1, by positivity, fun K hK Ψ Ψ₁ Ψ₂ so bound θ f fa quick => ?_⟩
  have K1 := K₀1.trans hK
  exact tells T0 K1 C0 D0 (fine.energy.continuousOn.comp y.cont fun s hs => inside (path_in hs)) (fun s hs => self _ (inside (path_in hs))) (core K hK Ψ so.cont bound θ f fa quick)
    fun B B0 hB w hw φ r => main K K1 Ψ Ψ₁ Ψ₂ so B B0 hB w hw φ r.cont r.moves r.start

/-- The number that bounds Hamilton's function. -/
theorem bound_ham {D C K E x : ℝ} {n : ℕ} (D0 : 0 ≤ D) (C0 : 0 ≤ C) (x0 : 0 < x) (E0 : 0 < E) (K1 : 1 ≤ K) (hK : (4 * D * C) ^ 2 ≤ K)
    (h : x ≤ D / √K * (C * x) + D / √K ^ (n + 1) * (C * x) + D / (E * √K) ^ (n + 1) * (C * x)) : E ≤ (1 + 2 * D * C) / √K := by
  have rK : 0 < √K := Real.sqrt_pos.mpr (by linarith)
  have DC := mul_nonneg D0 C0
  have a := two_parts K1 D0 C0 x0.le n
  have b : 2 * D * C / √K ≤ 1 / 2 := by
    rw [div_le_iff₀ rK]
    have := Real.le_sqrt_of_sq_le hK
    linarith
  have a' := a.trans (mul_le_mul_of_nonneg_right b x0.le)
  rw [le_div_iff₀ rK]
  by_contra! u
  have v0 : 0 < E * √K := by positivity
  have v := le_self_pow₀ (by linarith : 1 ≤ E * √K) (by omega : n + 1 ≠ 0)
  have e : D / (E * √K) ^ (n + 1) * (C * x) < 1 / 2 * x := by
    rw [show D / (E * √K) ^ (n + 1) * (C * x) = D * C / (E * √K) ^ (n + 1) * x by ring]
    refine mul_lt_mul_of_pos_right ?_ x0
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- The estimate of `Wholestory.places_time` for any packet along the history and any tube in `U`. -/
theorem places_any [CompleteSpace W] {X : Type*} [Fintype X] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ)
    {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (total fun x => times (C x) (N x)) T q₀ p) (inside : tube T R q₀ ⊆ U)
    {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (total fun x => times (C x) (N x)) T q₀ p M c A) :
    ∃ D, 0 ≤ D ∧ ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → (∀ x, Obeys (C x) K (tube T R q₀) Ψ) →
      ∀ B, 0 ≤ B → (∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ s l‖ ≤ B) → ∀ w, (∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ s ≤ w) →
      (∀ φ : ℝ → W, ContinuousOn φ (Icc 0 T) → (∀ s ∈ Ioo 0 T, HasDerivAt φ (-(Complex.I • (∑ x, N x (q₀ s) • (C x).energy (q₀ s)) (φ s))) s) → φ 0 = told K R q₀ p M c A Ψ 0 →
        ∀ t ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ t - φ t‖ ≤ D / √K * B + D / √K ^ (n + 1) * w)
      ∧ ∀ x, ∀ t ∈ Icc 0 T, ham (C x) (p t) (q₀ t) ≠ 0 → ∀ s ∈ Icc 0 T, ‖told K R q₀ p M c A Ψ s‖ ≤ D / √K * B + D / √K ^ (n + 1) * w + D / (|ham (C x) (p t) (q₀ t)| * √K) ^ (n + 1) * w := by
  obtain ⟨C', N', o', self', sN', e, at', state⟩ := Wholestory.stand_ins Uo o self sN y.cont inside
  have y' := motion_same e y
  have g' := goes_same e g
  obtain ⟨D₁, D₁0, h₁⟩ := many_times n o' self' sN' T0 R0 y' g'
  obtain ⟨D₂, D₂0, h₂⟩ := Wholestory.whole_story n o' self' sN' T0 R0 y' g'
  refine ⟨D₁ + D₂, by positivity, fun K K1 Ψ cΨ so B B0 hB w hw => ?_⟩
  obtain ⟨Ψ', cΨ', same, ob⟩ := state Ψ cΨ
  have rK := Real.sqrt_pos.mpr (by linarith : 0 < K)
  have w0 : 0 ≤ w := (Everyhistory.weight_nonneg K R q₀ M c Ψ 0).trans (hw 0 ⟨le_rfl, T0⟩)
  have z := fun s (hs : s ∈ Icc 0 T) => seen_same (p := p) (M := M) (c := c) (A := A) R0 K same hs
  have hB' : ∀ s ∈ Icc 0 T, ∀ l : List ι, l.length ≤ n + 2 → ‖beside K R q₀ p M c A Ψ' s l‖ ≤ B := fun s hs l hl => by rw [(z s hs).2.1 l]; exact hB s hs l hl
  have hw' : ∀ s ∈ Icc 0 T, weight K R q₀ M c Ψ' s ≤ w := fun s hs => by rw [(z s hs).2.2]; exact hw s hs
  refine ⟨fun φ cφ dφ start t ht => ?_, fun x t ht n0 s hs => ?_⟩
  · rw [← (z t ht).1]
    refine (h₁ K K1 Ψ' cΨ' (fun x => ob K x (so x)) B B0 hB' w hw' φ cφ (fun s hs => ?_) (by rw [(z 0 ⟨le_rfl, T0⟩).1]; exact start) t ht).trans ?_
    · have : ∀ x, N' x (q₀ s) • (C' x).energy (q₀ s) = N x (q₀ s) • (C x).energy (q₀ s) := fun x => by
        obtain ⟨a, b, -⟩ := at' s (Ioo_subset_Icc_self hs) x
        rw [a, b]
      simp only [this]
      exact dφ s hs
    · gcongr <;> linarith
  · rw [← (z s hs).1]
    have same' := (at' t ht x).2.2 (p t)
    have := h₂ K K1 Ψ' cΨ' (fun x => ob K x (so x)) B B0 hB' w hw' x t ht (by rw [same']; exact n0) s hs
    rw [same'] at this
    have a0 : 0 < |ham (C x) (p t) (q₀ t)| := abs_pos.mpr n0
    refine this.trans ?_
    gcongr <;> linarith

/-- **The same for one equation at each place**, as in `Wholestory.places_time`. `C x` is the equation of the place `x`, with coefficients that are smooth on the open set `U`, and `N x` any lapse that is smooth on `U`. The history belongs to these lapses and stays in `U`, with a tube of radius `R` in `U`. The states are continuous on `U` and obey the equation of every place near the history. They are at most `A₀` there, and near the start place they are a quick wave that fits the packet.

Then the history is contained in every such state with `K ≥ K₀` (`Tells`), with the energy `∑ x, N x • energy x`. And Hamilton's function of every place is at most `D / √K` at every moment of the history. So if there are such states for arbitrarily large `K`, Hamilton's function of every place is zero along the whole history. -/
theorem contained_places [CompleteSpace W] {X : Type*} [Fintype X] {U : Set (ι → ℝ)} (Uo : IsOpen U) {n : ℕ} {C : X → Law ι W} (o : ∀ x, SmoothOn U (C x) n) (self : ∀ x, ∀ q ∈ U, ∀ u v, ⟪(C x).energy q u, v⟫_ℂ = ⟪u, (C x).energy q v⟫_ℂ)
    {N : X → (ι → ℝ) → ℝ} (sN : ∀ x, ContDiffOn ℝ (n + 3 : ℕ) (N x) U) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) {q₀ p : ℝ → ι → ℝ} (y : Motion (total fun x => times (C x) (N x)) T q₀ p) (inside : tube T R q₀ ⊆ U)
    {M : ℝ → ι → ι → ℂ} {c : ℝ → ℂ} {A : ℝ → ℝ} (g : Goes (total fun x => times (C x) (N x)) T q₀ p M c A) (c0 : c 0 ≠ 0) (A₀ A₁ : ℝ) {a : ℝ} (a0 : 0 < a) :
    ∃ K₀ D, 1 ≤ K₀ ∧ 0 ≤ D ∧ ∀ K, K₀ ≤ K → ∀ Ψ : (ι → ℝ) → W, ContinuousOn Ψ U → (∀ x, Obeys (C x) K (tube T R q₀) Ψ) → (∀ q ∈ tube T R q₀, ‖Ψ q‖ ≤ A₀) →
      ∀ θ f, a ≤ ‖f‖ → Quick K R A₁ (q₀ 0) (p 0) (fun i j => (M 0 i j).re) θ f Ψ →
        Tells (n + 2) T R K D q₀ p M c A (fun s => ∑ x, N x (q₀ s) • (C x).energy (q₀ s)) f Ψ ∧ ∀ x, ∀ t ∈ Icc 0 T, |ham (C x) (p t) (q₀ t)| ≤ D / √K := by
  obtain ⟨K₀, B, K₀1, B0, core⟩ := contained_core_on (W := W) Uo (n + 2) T0 R0 (p := p) (A := A) y.cont inside g.held (number_cont g) c0 A₀ A₁ a0
  obtain ⟨D, D0, main⟩ := places_any Uo o self sN T0 R0 y inside g
  have DB := mul_nonneg D0 B0
  refine ⟨K₀ + (4 * D * B) ^ 2, 1 + (B + 2 * D * B), by nlinarith [sq_nonneg (4 * D * B)], by positivity, fun K hK Ψ cΨ so bound θ f fa quick => ?_⟩
  have hK' : K₀ ≤ K := by nlinarith [sq_nonneg (4 * D * B)]
  have K1 := K₀1.trans hK'
  have st := core K hK' Ψ cΨ bound θ f fa quick
  have E : ∀ x, ContinuousOn (fun s => N x (q₀ s) • (C x).energy (q₀ s)) (Icc 0 T) := fun x =>
    ((sN x).continuousOn.comp y.cont fun s hs => inside (path_in hs)).smul ((o x).energy.continuousOn.comp y.cont fun s hs => inside (path_in hs))
  have tl := tells T0 K1 B0 D0 (continuousOn_finset_sum _ fun x _ => E x) (fun s hs u v => places_self (fun x => self x _ (inside (path_in hs))) _ u v) st
    fun B B0 hB w hw φ r => (main K K1 Ψ cΨ so B B0 hB w hw).1 φ r.cont r.moves r.start
  refine ⟨⟨tl.toStarts.mono (by linarith), tl.solution, fun φ r => ?_⟩, fun x t ht => ?_⟩
  · exact follows_mono (tl.follows φ r) (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg K))
  · rcases eq_or_ne (ham (C x) (p t) (q₀ t)) 0 with e | e
    · rw [e, abs_zero]; positivity
    · refine (bound_ham (n := n) D0 B0 (norm_pos_iff.mpr st.some) (abs_pos.mpr e) K1 (by linarith) ?_).trans (div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg K))
      exact (main K K1 Ψ cΨ so _ (by positivity) st.beside _ st.weight).2 x t ht e 0 ⟨le_rfl, T0⟩
end

/-! ### Part E. A quick wave with a smooth phase -/

/-- Two phases differ at most as much as their angles. -/
theorem angles (α β : ℝ) : ‖Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β)‖ ≤ |α - β| := by
  have e : Complex.exp (Complex.I * α) - Complex.exp (Complex.I * β) = Complex.exp (Complex.I * β) * (Complex.exp (Complex.I * (α - β : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, mul_comm Complex.I (β : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [sq_abs, mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := α - β), Real.sin_sq_add_cos_sq (α - β)]

section
variable [DecidableEq ι]

/-- A smooth phase is given by its value, its slope and its bend, up to the third power of the distance. -/
theorem third {U : Set (ι → ℝ)} (Uo : IsOpen U) {R : ℝ} {z : ι → ℝ} (inside : Metric.closedBall z |R| ⊆ U) {σ : (ι → ℝ) → ℝ} (sσ : ContDiffOn ℝ 3 σ U) :
    ∃ L, 0 ≤ L ∧ ∀ x, far x ≤ R ^ 2 → |σ (z + x) - (σ z + ∑ i, hill σ z i * x i + 1 / 2 * ∑ i, x i * ∑ j, 2 * bowl σ z i j * x j)| ≤ L * √(far x) ^ 3 := by
  obtain ⟨k, kc, sub, kU⟩ := exists_compact_between (isCompact_closedBall z |R|) Uo inside
  obtain ⟨τ, sτ, same⟩ := extend (m := 3) Uo kc kU sσ
  obtain ⟨L, L0, hL⟩ := orders_near (m := 2) sτ (isCompact_closedBall z |R|)
  have near : τ =ᶠ[𝓝 z] σ := Filter.eventually_of_mem (isOpen_interior.mem_nhds (sub (Metric.mem_closedBall_self (abs_nonneg R)))) fun u hu => same u (interior_subset hu)
  have h1 : hill τ z = hill σ z := funext fun i => by rw [hill, hill, near.fderiv_eq]
  have h2 : bowl τ z = bowl σ z := funext fun i => funext fun j => by rw [bowl, bowl, near.fderiv.fderiv_eq]
  refine ⟨L, L0, fun x hx => ?_⟩
  have nx : ‖x‖ ≤ |R| := (norm_le_far x).trans (Real.sqrt_le_iff.mpr ⟨abs_nonneg R, by rwa [sq_abs]⟩)
  have t := hL z x fun t ht => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans nx
  have zx : z + x ∈ Metric.closedBall z |R| := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  rw [← three_orders τ z x, left, h1, h2, same _ (interior_subset (sub zx)), near.eq_of_nhds, Real.norm_eq_abs] at t
  have e : 1 / 2 * ∑ i, x i * ∑ j, 2 * bowl σ z i j * x j = ∑ i, x i * ∑ j, bowl σ z i j * x j := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine le_trans (le_of_eq ?_) (t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) (norm_le_far x) 3) L0))
  congr 1
  ring

omit [DecidableEq ι] in
/-- A smooth content changes at most in proportion to the distance. -/
theorem firsts {U : Set (ι → ℝ)} (Uo : IsOpen U) {R : ℝ} {z : ι → ℝ} (inside : Metric.closedBall z |R| ⊆ U) {g : (ι → ℝ) → W} (sg : ContDiffOn ℝ 1 g U) :
    ∃ L, 0 ≤ L ∧ ∀ x, far x ≤ R ^ 2 → ‖g (z + x) - g z‖ ≤ L * √(far x) := by
  obtain ⟨g', sg', same⟩ := extend (m := 1) Uo (isCompact_closedBall z |R|) inside sg
  obtain ⟨L, L0, hL⟩ := steady_near sg' (isCompact_closedBall z |R|)
  refine ⟨L, L0, fun x hx => ?_⟩
  have nx : ‖x‖ ≤ |R| := (norm_le_far x).trans (Real.sqrt_le_iff.mpr ⟨abs_nonneg R, by rwa [sq_abs]⟩)
  have t := hL z x (fun t ht => by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans nx) 1 ⟨zero_le_one, le_rfl⟩
  have zx : z + x ∈ Metric.closedBall z |R| := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  rw [one_smul, same _ zx, same z (Metric.mem_closedBall_self (abs_nonneg R))] at t
  exact t.trans (mul_le_mul_of_nonneg_left (norm_le_far x) L0)

/-- **A quick wave with a smooth phase, a smooth size and a smooth content fits every packet that has its slope and its bend.** Let the state be `a (q) exp (i K σ (q)) f (q)` in the ball with the middle `z` and the radius `|R|`, up to an error of at most `A₂ / √K`. Let `σ` have three orders, and `a` and `f` one order, on an open set around this ball. Then `Quick` holds, with one constant `A₁` for all `K ≥ 1` and all such states. The slope is that of `σ` at `z`, and the bend is `2 * bowl σ z`, which is the matrix of the second slopes of `σ` at `z`, in the middle between both orders. -/
theorem quick_wave {U : Set (ι → ℝ)} (Uo : IsOpen U) {R : ℝ} {z : ι → ℝ} (inside : Metric.closedBall z |R| ⊆ U) {σ : (ι → ℝ) → ℝ} (sσ : ContDiffOn ℝ 3 σ U) {a : (ι → ℝ) → ℂ} (sa : ContDiffOn ℝ 1 a U) {f : (ι → ℝ) → W} (sf : ContDiffOn ℝ 1 f U) (A₂ : ℝ) :
    ∃ A₁, ∀ K, 1 ≤ K → ∀ Ψ : (ι → ℝ) → W, (∀ x, far x ≤ R ^ 2 → ‖Ψ (z + x) - (a (z + x) * Complex.exp (Complex.I * (K * σ (z + x) : ℝ))) • f (z + x)‖ ≤ A₂ / √K) →
      Quick K R A₁ z (hill σ z) (fun i j => 2 * bowl σ z i j) (σ z) (a z • f z) Ψ := by
  obtain ⟨L, L0, hL⟩ := third Uo inside sσ
  obtain ⟨L', L'0, hL'⟩ := firsts (g := fun q => a q • f q) Uo inside (((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] W →L[ℝ] W).contDiff.comp_contDiffOn sa).clm_apply sf)
  refine ⟨|A₂| + L' + L * ‖a z • f z‖, fun K K1 Ψ near x hx => ?_⟩
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  set θ := σ z + ∑ i, hill σ z i * x i + 1 / 2 * ∑ i, x i * ∑ j, 2 * bowl σ z i j * x j
  have s : Ψ (z + x) - Complex.exp (Complex.I * (K * θ : ℝ)) • a z • f z = (Ψ (z + x) - (a (z + x) * Complex.exp (Complex.I * (K * σ (z + x) : ℝ))) • f (z + x))
      + Complex.exp (Complex.I * (K * σ (z + x) : ℝ)) • (a (z + x) • f (z + x) - a z • f z) + (Complex.exp (Complex.I * (K * σ (z + x) : ℝ)) - Complex.exp (Complex.I * (K * θ : ℝ))) • a z • f z := by
    rw [mul_comm (a (z + x)), mul_smul]
    module
  have b : ‖Complex.exp (Complex.I * (K * σ (z + x) : ℝ)) - Complex.exp (Complex.I * (K * θ : ℝ))‖ ≤ K * (L * √(far x) ^ 3) := by
    refine (angles _ _).trans ?_
    rw [← mul_sub, abs_mul, abs_of_pos K0]
    exact mul_le_mul_of_nonneg_left (hL x hx) K0.le
  have n : ‖Complex.exp (Complex.I * (K * σ (z + x) : ℝ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have near := near x hx
  have far' := hL' x hx
  rw [s]
  have r0 := Real.sqrt_nonneg (far x)
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul (Complex.exp _ - _), n, one_mul]
  calc _ ≤ |A₂| * (1 / √K) + L' * √(far x) + K * (L * √(far x) ^ 3) * ‖a z • f z‖ := by
        gcongr
        exact near.trans (by rw [mul_one_div]; gcongr; exact le_abs_self A₂)
    _ = |A₂| * (1 / √K) + L' * √(far x) + L * ‖a z • f z‖ * (K * √(far x) ^ 3) := by ring
    _ ≤ (|A₂| + L' + L * ‖a z • f z‖) * (1 / √K) + (|A₂| + L' + L * ‖a z • f z‖) * √(far x) + (|A₂| + L' + L * ‖a z • f z‖) * (K * √(far x) ^ 3) := by
        have h1 : 0 ≤ |A₂| := abs_nonneg _
        have h2 : 0 ≤ L * ‖a z • f z‖ := by positivity
        gcongr <;> linarith
    _ = _ := by ring
end

/-! ### Part F. Examples -/

variable [DecidableEq ι] {J : Type*} [Fintype J]

/-- The metric of the place `x` in the example: only the heavy variable `x` counts. -/
def spot (x : ι) (_ : ι → ℝ) (i j : ι) : ℝ := if i = x ∧ j = x then 1 else 0

/-- The equation of the place `x` in the example, `K⁻² ∂ₓ ∂ₓ Ψ = -Ψ + 2 K⁻¹ h x Ψ`. -/
noncomputable def place (h : ι → W →L[ℂ] W) (x : ι) : Law ι W := weak (spot x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => -1) fun _ => h x

theorem place_fine (h : ι → W →L[ℂ] W) (x : ι) (n : ℕ) : Fine univ n (spot x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => -1) fun _ => h x where
  metric i j := contDiffOn_const
  even q _ i j := by simp only [spot, and_comm]
  shift i := contDiffOn_const
  single i := contDiffOn_const
  rest := contDiffOn_const
  loss := contDiffOn_const
  V := contDiffOn_const
  energy := contDiffOn_const

/-- The exact slope of a wave whose content has the energy `e`. -/
noncomputable def pace (K e : ℝ) : ℝ := √(K ^ 2 - 2 * K * e)

/-- The state of the example: a sum of plane waves, each with its own content. -/
noncomputable def waves (K : ℝ) (e : J → ι → ℝ) (f : J → W) (q : ι → ℝ) : W := ∑ j, Complex.exp (Complex.I * (∑ x, pace K (e j x) * q x : ℝ)) • f j

omit [DecidableEq ι] in
theorem waves_cont (K : ℝ) (e : J → ι → ℝ) (f : J → W) : Continuous (waves K e f) := by unfold waves; fun_prop

theorem waves_slope (K : ℝ) (e : J → ι → ℝ) (f : J → W) (i : ι) : SlopeOn univ (along i) (waves K e f) (waves K e fun j => (Complex.I * pace K (e j i)) • f j) := fun q _ => by
  refine HasDerivAt.fun_sum fun j _ => ?_
  have l : ∀ t : ℝ, ∑ x, pace K (e j x) * (q + t • along i) x = ∑ x, pace K (e j x) * q x + pace K (e j i) * t := fun t => by
    have s : ∑ x, pace K (e j x) * (t * along i x) = pace K (e j i) * t := by
      rw [Finset.sum_eq_single i (fun x _ hx => by rw [along_other hx]; ring) fun h => absurd (Finset.mem_univ i) h, along_self, mul_one]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, s]
  simp only [l]
  have d : HasDerivAt (fun t : ℝ => ((∑ x, pace K (e j x) * q x + pace K (e j i) * t : ℝ) : ℂ)) (pace K (e j i) : ℂ) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (pace K (e j i))).const_add (∑ x, pace K (e j x) * q x)).ofReal_comp
    simpa using this
  have := ((d.const_mul Complex.I).cexp).smul_const (f j)
  simp only [mul_zero, add_zero] at this
  rwa [mul_smul] at this

/-- **These waves solve the equation of every place.** The contents `f j` have the energies `e j x`. -/
theorem waves_solve {h : ι → W →L[ℂ] W} {e : J → ι → ℝ} {f : J → W} (eig : ∀ x j, h x (f j) = (e j x : ℂ) • f j) {K : ℝ} (K0 : 0 < K) (large : ∀ j x, 2 * |e j x| ≤ K) (x : ι) :
    Solves univ K (spot x) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => -1) (fun _ => h x) (waves K e f) (fun i => waves K e fun j => (Complex.I * pace K (e j i)) • f j)
      fun i i' => waves K e fun j => (Complex.I * pace K (e j i')) • (Complex.I * pace K (e j i)) • f j where
  cont := (waves_cont K e _).continuousOn
  cont₁ i := (waves_cont K e _).continuousOn
  cont₂ i i' := (waves_cont K e _).continuousOn
  slope i := waves_slope K e f i
  slope₁ i i' := waves_slope K e _ i'
  equation q _ := by
    have one : ∀ F : ι → ι → W, ∑ i, ∑ j, (spot x q i j : ℂ) • F i j = F x x := fun F => by
      rw [Finset.sum_eq_single x (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [spot, hi]) fun h => absurd (Finset.mem_univ x) h,
        Finset.sum_eq_single x (fun j _ hj => by simp [spot, hj]) fun h => absurd (Finset.mem_univ x) h]
      simp [spot]
    rw [one]
    simp only [Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, smul_zero, mul_zero, add_zero]
    simp only [waves, map_sum, map_smul, eig, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have s : (pace K (e j x) : ℂ) ^ 2 = (K : ℂ) ^ 2 - 2 * K * e j x := by
      have := Real.sq_sqrt (show 0 ≤ K ^ 2 - 2 * K * e j x by nlinarith [large j x, le_abs_self (e j x)])
      rw [pace]
      exact_mod_cast this
    have k : (K : ℂ) ≠ 0 := by exact_mod_cast K0.ne'
    simp only [smul_smul, ← add_smul]
    congr 1
    push_cast
    field_simp
    linear_combination (pace K (e j x) : ℂ) ^ 2 * Complex.I_sq - s

/-- The exact slope differs from `K` by at most twice the energy. -/
theorem pace_near {K e : ℝ} (K0 : 0 < K) (large : 2 * |e| ≤ K) : |pace K e - K| ≤ 2 * |e| := by
  have s : pace K e ^ 2 = K ^ 2 - 2 * K * e := Real.sq_sqrt (by nlinarith [le_abs_self e])
  have p0 : 0 ≤ pace K e := Real.sqrt_nonneg _
  have m : |pace K e - K| * (pace K e + K) = 2 * |e| * K := by
    rw [← abs_of_pos (by linarith : 0 < pace K e + K), ← abs_mul, show (pace K e - K) * (pace K e + K) = -(2 * K) * e by linear_combination s, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < 2 * K)]
    ring
  nlinarith [abs_nonneg (pace K e - K), mul_nonneg (abs_nonneg (pace K e - K)) p0]

omit [DecidableEq ι] in
theorem waves_bound (K : ℝ) (e : J → ι → ℝ) (f : J → W) (q : ι → ℝ) : ‖waves K e f q‖ ≤ ∑ j, ‖f j‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])

omit [DecidableEq ι] in
/-- Near the place zero the waves are one quick wave with the slope one in every direction. -/
theorem waves_quick {K : ℝ} (K1 : 1 ≤ K) (R : ℝ) {e : J → ι → ℝ} (f : J → W) (large : ∀ j x, 2 * |e j x| ≤ K) :
    Quick K R (∑ j, (∑ x, 2 * |e j x|) * ‖f j‖) 0 (fun _ => 1) (fun _ _ => 0) 0 (∑ j, f j) (waves K e f) := fun x _ => by
  have K0 : 0 < K := by linarith
  have rK := Real.sqrt_pos.mpr K0
  have r0 := Real.sqrt_nonneg (far x)
  have S0 : 0 ≤ ∑ j, (∑ x, 2 * |e j x|) * ‖f j‖ := Finset.sum_nonneg fun j _ => mul_nonneg (Finset.sum_nonneg fun x _ => by positivity) (norm_nonneg _)
  rw [waves, Finset.smul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ j, (∑ i, 2 * |e j i|) * ‖f j‖ * √(far x) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [← sub_smul, norm_smul]
        have a : |∑ i, pace K (e j i) * (0 + x) i - K * (0 + ∑ i, 1 * x i + 1 / 2 * ∑ i, x i * ∑ j, 0 * x j)| ≤ (∑ i, 2 * |e j i|) * √(far x) := by
          have : ∑ i, pace K (e j i) * (0 + x) i - K * (0 + ∑ i, 1 * x i + 1 / 2 * ∑ i, x i * ∑ j, 0 * x j) = ∑ i, (pace K (e j i) - K) * x i := by
            simp only [zero_add, one_mul, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (pace_near K0 (large j i)) (one_le x i) (abs_nonneg _) (by positivity)
        calc _ ≤ (∑ i, 2 * |e j i|) * √(far x) * ‖f j‖ := mul_le_mul_of_nonneg_right ((angles _ _).trans a) (norm_nonneg _)
          _ = _ := by ring
    _ = (∑ j, (∑ i, 2 * |e j i|) * ‖f j‖) * √(far x) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by have : 0 ≤ 1 / √K := by positivity
                                           have : 0 ≤ K * √(far x) ^ 3 := by positivity
                                           linarith) S0

/-- Hamilton's function of the example: each place `x` has `p x ^ 2 - 1`, with the lapse `N x`. -/
theorem sum_ham (h : ι → W →L[ℂ] W) (N : ι → ℝ) (p q : ι → ℝ) :
    ham (total fun x => times (place h x) fun _ => N x) p q = ∑ x, N x * (p x ^ 2 - 1) ∧ ∀ i, speed (total fun x => times (place h x) fun _ => N x) p q i = N i * p i := by
  have g : ∀ i j, ∑ x, N x * spot x q i j = if i = j then N i else 0 := fun i j => by
    by_cases ij : i = j
    · subst ij
      rw [if_pos rfl, Finset.sum_eq_single i (fun x _ hx => by simp [spot, hx.symm]) fun h => absurd (Finset.mem_univ i) h]
      simp [spot]
    · rw [if_neg ij]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [spot, if_neg fun a => ij (a.1.trans a.2.symm), mul_zero]
  refine ⟨?_, fun i => ?_⟩
  · simp only [ham, total, Anylapse.times, place, weak, g, mul_zero, Finset.sum_const_zero, zero_mul, add_zero, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [speed, total, Anylapse.times, place, weak, g, mul_zero, Finset.sum_const_zero, add_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The history of the example: the heavy variable `x` moves with the speed `N x`. -/
theorem line_motion (h : ι → W →L[ℂ] W) (N : ι → ℝ) (T : ℝ) : Motion (total fun x => times (place h x) fun _ => N x) T (fun s x => s * N x) fun _ _ => 1 where
  goes s _ i := by
    rw [(sum_ham h N _ _).2]
    simpa using (hasDerivAt_id s).mul_const (N i)
  pushed s _ i := by
    have e : ham (total fun x => times (place h x) fun _ => N x) (fun _ => 1) = fun _ => 0 := funext fun q => by rw [(sum_ham h N _ q).1]; simp
    have z : hill (ham (total fun x => times (place h x) fun _ => N x) fun _ => 1) (fun x => s * N x) i = 0 := by rw [e, hill]; simp
    rw [z, mul_zero]
    exact hasDerivAt_const s 1

/-- **An example with one equation at each place, and with nothing left to assume about the state.** There is a heavy variable for each place `x`, with the equation `K⁻² ∂ₓ ∂ₓ Ψ = -Ψ + 2 K⁻¹ h x Ψ`. The energies `h x` are self-adjoint. The contents `f j` are states of fixed energy for all of them, and their sum is not zero. The lapses `N x` are any numbers.

Then the state `waves` solves the equation of every place for large `K`, and it contains the history in which each heavy variable moves with the speed `N x`: what the state says about the content follows Schrödinger's equation with the energy `∑ x, N x • h x` and the relative error `C / √K`. -/
theorem example_places [CompleteSpace W] {h : ι → W →L[ℂ] W} (self : ∀ x u v, ⟪h x u, v⟫_ℂ = ⟪u, h x v⟫_ℂ) {e : J → ι → ℝ} {f : J → W} (eig : ∀ x j, h x (f j) = (e j x : ℂ) • f j) (some : ∑ j, f j ≠ 0) (N : ι → ℝ) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) :
    ∃ M c A, Goes (total fun x => times (place h x) fun _ => N x) T (fun s x => s * N x) (fun _ _ => 1) M c A ∧ c 0 = 1 ∧ ∃ K₀ C, 1 ≤ K₀ ∧ 0 ≤ C ∧ ∀ K, K₀ ≤ K →
      (∀ x, Obeys (place h x) K (tube T R fun s x => s * N x) (waves K e f)) ∧ Tells 2 T R K C (fun s x => s * N x) (fun _ _ => 1) M c A (fun _ => ∑ x, N x • h x) (∑ j, f j) (waves K e f) := by
  have y := line_motion h N T
  have o : ∀ x, SmoothOn univ (place h x) 0 := fun x => weak_smooth isOpen_univ (place_fine h x 0)
  have sN : ∀ x, ContDiffOn ℝ (0 + 3 : ℕ) (fun _ : ι → ℝ => N x) univ := fun x => contDiffOn_const
  obtain ⟨M, c, A, M0, c0, -, -, g, -⟩ := Wholestory.places_time isOpen_univ o (fun x q _ => self x) sN T0 y (fun _ _ => mem_univ _) (M₀ := fun i j => if i = j then Complex.I else 0)
    (fun i j => by simp only [eq_comm]) fun x x0 => by
      have e : ∑ i, ∑ j, x i * (if i = j then Complex.I else 0 : ℂ).im * x j = far x := Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) fun h => absurd (Finset.mem_univ i) h]
        simp [sq]
      rw [e]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp x0
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by have : x i ≠ 0 := hi; positivity⟩
  obtain ⟨K₀, C, K₀1, C0, main⟩ := contained_places isOpen_univ o (fun x q _ => self x) sN T0 R0 y (subset_univ _) g (by rw [c0]; exact one_ne_zero) (∑ j, ‖f j‖) (∑ j, (∑ x, 2 * |e j x|) * ‖f j‖) (norm_pos_iff.mpr some)
  have E0 : 0 ≤ ∑ j, ∑ x, 2 * |e j x| := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun x _ => by positivity
  refine ⟨M, c, A, g, c0, K₀ + ∑ j, ∑ x, 2 * |e j x|, C, by linarith, C0, fun K hK => ?_⟩
  have K1 : 1 ≤ K := by linarith
  have large : ∀ j x, 2 * |e j x| ≤ K := fun j x => by
    have a := Finset.single_le_sum (f := fun x => 2 * |e j x|) (fun x _ => by positivity) (Finset.mem_univ x)
    have b := Finset.single_le_sum (f := fun j => ∑ x, 2 * |e j x|) (fun j _ => Finset.sum_nonneg fun x _ => by positivity) (Finset.mem_univ j)
    simp only at a b
    linarith
  have so : ∀ x, Obeys (place h x) K (tube T R fun s x => s * N x) (waves K e f) := fun x =>
    strong_weak isOpen_univ (Historywave.tube y.cont) (subset_univ _) (place_fine h x 0).fit (waves_solve eig (by linarith) large x)
  refine ⟨so, (main K (by linarith) _ (waves_cont K e f).continuousOn so (fun q _ => waves_bound K e f q) 0 _ le_rfl ?_).1⟩
  have q := waves_quick K1 R f large
  have z : (fun x => (0 : ℝ) * N x) = 0 := funext fun x => zero_mul _
  have m : (fun i j => (M 0 i j).re) = fun _ _ => 0 := by
    rw [M0]
    funext i j
    by_cases ij : i = j <;> simp [ij]
  simp only [z, m]
  exact q

/-- **An example without any condition left.** One heavy variable with the equation `K⁻² Ψ'' = -Ψ + 2 K⁻¹ h Ψ`. The content has finitely many dimensions, `h` is any self-adjoint energy, and `f ≠ 0` is any content. Then there is a family of states that solves this equation for large `K`. Each state contains the history `q = s` from `0` to `T`, with the content `f` at the start, up to a phase and `C / √K`, and the content follows Schrödinger's equation with the energy `h` and the relative error `C / √K`. -/
theorem example_one [FiniteDimensional ℂ W] {h : W →L[ℂ] W} (self : ∀ u v, ⟪h u, v⟫_ℂ = ⟪u, h v⟫_ℂ) {f : W} (f0 : f ≠ 0) {T R : ℝ} (T0 : 0 ≤ T) (R0 : 0 < R) :
    ∃ (Ψ : ℝ → (Unit → ℝ) → W) (M : ℝ → Unit → Unit → ℂ) (c : ℝ → ℂ) (A : ℝ → ℝ) (K₀ C : ℝ), 1 ≤ K₀ ∧ 0 ≤ C ∧ ∀ K, K₀ ≤ K →
      Obeys (place (fun _ : Unit => h) ()) K (tube T R fun s _ => s) (Ψ K) ∧ Tells 2 T R K C (fun s _ => s) (fun _ _ => 1) M c A (fun _ => h) f (Ψ K) := by
  haveI : CompleteSpace W := FiniteDimensional.complete ℂ W
  have sym : (h : W →ₗ[ℂ] W).IsSymmetric := self
  let b := sym.eigenvectorBasis rfl
  have lev : ∀ j, h (b j) = (sym.eigenvalues rfl j : ℂ) • b j := sym.apply_eigenvectorBasis rfl
  have s : ∑ j, ⟪b j, f⟫_ℂ • b j = f := b.sum_repr' f
  obtain ⟨M, c, A, -, -, K₀, C, K₀1, C0, main⟩ := example_places (h := fun _ : Unit => h) (fun _ => self) (e := fun j _ => sym.eigenvalues rfl j) (f := fun j => ⟪b j, f⟫_ℂ • b j)
    (fun _ j => by rw [map_smul, lev, smul_comm]) (by rw [s]; exact f0) (fun _ => 1) T0 R0
  refine ⟨fun K => waves K (fun j _ => sym.eigenvalues rfl j) fun j => ⟪b j, f⟫_ℂ • b j, M, c, A, K₀, C, K₀1, C0, fun K hK => ?_⟩
  have := main K hK
  simp only [mul_one, Finset.univ_unique, Finset.sum_singleton, one_smul, s] at this
  exact ⟨this.1 (), this.2⟩

#print axioms falls
#print axioms far_cont
#print axioms far_smul
#print axioms root_smul
#print axioms bell_le
#print axioms bell
#print axioms scaled
#print axioms bells
#print axioms bells_int
#print axioms phases
#print axioms hold_cont
#print axioms hold_smul
#print axioms cut_nonneg
#print axioms mass_int
#print axioms mass_low
#print axioms wave_le
#print axioms told_near
#print axioms weight_le
#print axioms besides_le
#print axioms content_near
#print axioms contained_core
#print axioms runs_exist
#print axioms Starts.mono
#print axioms two_parts
#print axioms tells
#print axioms follows_mono
#print axioms places_self
#print axioms number_cont
#print axioms contained
#print axioms contained_core_on
#print axioms contained_usual
#print axioms bound_ham
#print axioms places_any
#print axioms contained_places
#print axioms angles
#print axioms third
#print axioms firsts
#print axioms quick_wave
#print axioms place_fine
#print axioms waves_cont
#print axioms waves_slope
#print axioms waves_solve
#print axioms pace_near
#print axioms waves_bound
#print axioms waves_quick
#print axioms sum_ham
#print axioms line_motion
#print axioms example_places
#print axioms example_one
end Contained
