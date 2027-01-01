import MovingGaugeStatistic

/-! # Scale recovery from measurements with a vanishing perturbation -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory

def stat (Y : ℕ → ℝ) (k : ℕ) := avg (fun n => (Y n)^2) k

variable {L : ℝ}

private theorem avg_mul (Y Z : ℕ → ℝ) (k : ℕ) :
    (avg (fun n => Y n * Z n) k)^2 ≤ stat Y k * stat Z k := by
  unfold stat avg
  rw [mul_pow,mul_mul_mul_comm _ _ _ (∑ i ∈ Finset.range (2^k), Z i^2),← pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem stable {Y Z : ℕ → ℝ} (hy : Tendsto (stat Y) atTop (𝓝 L))
    (hz : Tendsto Z atTop (𝓝 0)) :
    Tendsto (stat (fun n => Y n + Z n)) atTop (𝓝 L) := by
  have he : Tendsto (stat Z) atTop (𝓝 0) := avg_limit (by simpa using hz.pow 2)
  have ht := (hy.mul he).sqrt
  rw [mul_zero,Real.sqrt_zero] at ht
  have hc : Tendsto (avg (fun n => Y n * Z n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) ht
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (avg_mul Y Z k)
  have hd : stat (fun n => Y n + Z n) =
      fun k => stat Y k + 2 * avg (fun n => Y n * Z n) k + stat Z k := by
    funext k
    simp only [stat,avg,add_sq,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
    ring
  rw [hd]
  simpa using (hy.add (hc.const_mul 2)).add he

/-- A dependent sequence of measurements with an absolutely summable
row bound on covariances of their squares. The perturbation can depend on
the same random inputs. No almost sure bound on the leading process. -/
theorem recover {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y R : ℕ → Ω → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hm : ∀ n, Measurable (Y n)) (ha : Tendsto a atTop (𝓝 L))
    (hi : ∀ i j, Integrable (fun x => (Y i x^2-a i)*(Y j x^2-a j)) μ)
    (hc : ∀ i n, ∑ j ∈ Finset.range n, (∫ x, (Y i x^2-a i)*(Y j x^2-a j) ∂μ) ≤ C)
    (hr : ∀ᵐ x ∂μ, Tendsto (fun i => R i x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (stat (fun n => Y n x + R n x)) atTop (𝓝 L) := by
  have ht := fluctuation (Z:=fun n x => Y n x^2 - a n)
    (fun n => ((hm n).pow_const 2).sub measurable_const) hi hc
  filter_upwards [ht,hr] with x hx hr'
  apply stable _ hr'
  have h := hx.add (avg_limit ha)
  rw [zero_add] at h
  apply h.congr
  intro k
  dsimp only [avg,stat]
  rw [Finset.sum_sub_distrib]
  ring

#print axioms stable
#print axioms recover
end ADM.MovingGauge
