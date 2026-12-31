import MovingGaugeDensity
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Strong recovery of the diagonal energy of a scale process -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {C L : ℝ}

/-- A square-summable sequence in the product of counting measure with μ
converges to zero almost everywhere in the second argument. -/
theorem vanish {Z : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (Z n))
    (hi : ∀ n, Integrable (fun x => Z n x ^ 2) μ)
    (hs : Summable fun n => ∫ x, Z n x ^ 2 ∂μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => Z n x) atTop (𝓝 0) := by
  let f (n : ℕ) (x : Ω) := ENNReal.ofReal (Z n x ^ 2)
  have hf (n : ℕ) : Measurable (f n) := ((hm n).pow_const 2).ennreal_ofReal
  have hsum : (∫⁻ x, ∑' n, f n x ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun n => (hf n).aemeasurable)]
    have hp (n : ℕ) : (∫⁻ x, f n x ∂μ) = ENNReal.ofReal (∫ x, Z n x ^ 2 ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ => sq_nonneg _)).symm
    simp_rw [hp]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => sq_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hf) hsum] with x hx
  have h := (ENNReal.summable_toReal hx.ne).tendsto_atTop_zero.sqrt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [f,ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq_eq_abs,Real.sqrt_zero,
    Real.norm_eq_abs] using h

/-- Average the *first* 2^k scales, with no independence required. -/
def avg (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((2^k : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (2^k), Y i

theorem avg_limit {Y : ℕ → ℝ} (hy : Tendsto Y atTop (𝓝 L)) :
    Tendsto (avg Y) atTop (𝓝 L) := by
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop := Nat.tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)
  have hs := hy.cesaro.comp ht
  simpa only [Function.comp_def,avg] using hs

theorem fluctuation {Z : ℕ → Ω → ℝ} (hm : ∀ n, Measurable (Z n))
    (hi : ∀ i j, Integrable (fun x => Z i x * Z j x) μ)
    (hc : ∀ i n, ∑ j ∈ Finset.range n, (∫ x, Z i x * Z j x ∂μ) ≤ C) :
    ∀ᵐ x ∂μ, Tendsto (avg (fun n => Z n x)) atTop (𝓝 0) := by
  let A (k : ℕ) (x : Ω) := avg (fun n => Z n x) k
  let T (s : Finset ℕ) (x : Ω) := ∑ i ∈ s, ∑ j ∈ s, Z i x * Z j x
  have hm' (k : ℕ) : Measurable (A k) :=
    measurable_const.mul (Finset.measurable_sum _ fun n _ => hm n)
  have inner (s : Finset ℕ) (i : ℕ) :
      Integrable (fun x => ∑ j ∈ s, Z i x * Z j x) μ :=
    integrable_finset_sum _ (fun j _ => hi i j)
  have he (k : ℕ) : (fun x => A k x^2) =
      fun x => ((↑(2^k:ℕ) : ℝ)⁻¹)^2 * T (Finset.range (2^k)) x := by
    funext x
    dsimp only [A,avg,T]
    rw [mul_pow,pow_two (∑ i ∈ Finset.range (2^k), Z i x), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hi' (k : ℕ) : Integrable (fun x => A k x ^ 2) μ := by
    rw [he]
    exact (integrable_finset_sum _ (fun i _ => inner _ i)).const_mul _
  refine vanish hm' hi' (Summable.of_nonneg_of_le
    (fun n => integral_nonneg fun _ => sq_nonneg _) ?_
    ((summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_right C))
  intro k
  rw [he,integral_const_mul]
  have ht (n : ℕ) : (∫ x, T (Finset.range n) x ∂μ) ≤ n*C := by
    unfold T
    rw [integral_finset_sum _ (fun i _ => inner _ i)]
    refine (Finset.sum_le_sum (g:=fun _ => C) fun i _ => ?_).trans_eq (by simp)
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    exact hc i n
  refine (mul_le_mul_of_nonneg_left (ht _) (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [div_pow,one_pow]
  field_simp

#print axioms vanish
#print axioms fluctuation
end ADM.MovingGauge
