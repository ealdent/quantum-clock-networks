import MovingGaugeLimit
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Square-integrable likelihood and the square-root state -/
noncomputable section
namespace ADM.MovingGauge
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
open MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} {C : ℝ}

def likelihood (ν μ : Measure E) (x : E) := (ν.rnDeriv μ x).toReal

section
variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem Dual.square (hl : Dual μ ν C) (hC : 0 < C) :
    Integrable (fun x => likelihood ν μ x ^ 2) μ ∧
      (∫ x, likelihood ν μ x ^ 2 ∂μ) ≤ C := by
  let f := likelihood ν μ
  let g (n : ℕ) (x : E) := min (f x) (n : ℝ)
  have hf : Measurable f := (ν.measurable_rnDeriv μ).ennreal_toReal
  have hg (n : ℕ) : Measurable (g n) := hf.min measurable_const
  have hp (n : ℕ) (x : E) : 0 ≤ g n x := le_min ENNReal.toReal_nonneg (by positivity)
  have hb (n : ℕ) (x : E) : ‖g n x‖ ≤ n := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp n x)]
    exact min_le_right _ _
  have hc (n : ℕ) : (∫⁻ x, ENNReal.ofReal (g n x ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    have hgg := bounded_sq (μ:=μ) (hg n) (hb n)
    rw [← ofReal_integral_eq_lintegral_ofReal hgg (Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hi := hl.measurable hC.le (hg n) (hb n) C
    have he : (∫ x, g n x^2 ∂μ) ≤ ∫ x, g n x ∂ν := by
      have ha := hl.ac hC.le
      rw [← integral_rnDeriv_smul ha]
      refine integral_mono hgg ((integrable_rnDeriv_smul_iff ha).mpr
        (bounded_int (hg n) (hb n))) fun x => ?_
      change g n x^2 ≤ f x * g n x
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hp n x)
    apply le_of_mul_le_mul_left _ hC
    linarith only [hi,mul_le_mul_of_nonneg_left he hC.le]
  have hlim : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ ENNReal.ofReal C := by
    have ht (x : E) : Tendsto (fun n => ENNReal.ofReal (g n x^2)) atTop
        (𝓝 (ENNReal.ofReal (f x ^ 2))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n h
      simp only [g,min_eq_left h]
    rw [lintegral_congr (fun x => (ht x).liminf_eq.symm)]
    exact (lintegral_liminf_le (fun n => ((hg n).pow_const 2).ennreal_ofReal)).trans
      (liminf_le_of_frequently_le' (.of_forall hc))
  have hm := (hf.pow_const 2).aestronglyMeasurable (μ:=μ)
  have hp' : 0 ≤ᶠ[ae μ] fun x => f x ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  refine ⟨⟨hm,(hasFiniteIntegral_iff_ofReal hp').mpr
    (hlim.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp' hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim).trans_eq (ENNReal.toReal_ofReal hC.le)

end
/-- Quadratic control of a square root of a Radon--Nikodym derivative. -/
theorem Dual.hellinger [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hl : Dual μ ν C) (hC : 0 < C) :
    Integrable (fun x => (Real.sqrt (likelihood ν μ x) - 1)^2) μ ∧
     (∫ x, (Real.sqrt (likelihood ν μ x) - 1)^2 ∂μ) ≤ C-1 := by
  let f := likelihood ν μ
  have ha := hl.ac hC.le
  have hf : Measurable f := (ν.measurable_rnDeriv μ).ennreal_toReal
  have hi : Integrable f μ := by
    simpa only [smul_eq_mul,mul_one] using
      ((integrable_rnDeriv_smul_iff ha).mpr (integrable_const (1:ℝ)))
  have hm : (∫ x, f x ∂μ) = 1 := by
    unfold f likelihood
    rw [Measure.integral_toReal_rnDeriv ha]
    simp
  obtain ⟨h2,he⟩ := hl.square hC
  have hs (x : E) : (Real.sqrt (f x) - 1)^2 ≤ f x^2 - 2 * f x + 1 := by
    have ht := Real.sqrt_nonneg (f x)
    have hp : 0 ≤ f x := ENNReal.toReal_nonneg
    have hh := Real.sq_sqrt hp
    have ha : (Real.sqrt (f x) - 1)^2 ≤
        ((Real.sqrt (f x) - 1) * (Real.sqrt (f x) + 1))^2 := by
      rw [mul_pow]
      exact le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    rwa [show (Real.sqrt (f x) - 1) * (Real.sqrt (f x) + 1) = f x - 1 by linarith,
      show (f x - 1)^2 = f x^2 - 2*f x + 1 by ring] at ha
  have ht : Integrable (fun x => f x^2 - 2*f x + 1) μ :=
    (h2.sub (hi.const_mul 2)).add (integrable_const 1)
  have hh : Integrable (fun x => (Real.sqrt (f x)-1)^2) μ := by
    refine ht.mono' ((hf.sqrt.sub measurable_const).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hs x
  refine ⟨hh,(integral_mono hh ht hs).trans ?_⟩
  change Integrable (fun x => f x^2) μ at h2
  have hd : Integrable (fun x => f x^2 - 2*f x) μ := h2.sub (hi.const_mul 2)
  rw [integral_add hd (integrable_const _),
    integral_sub h2 (hi.const_mul 2),integral_const_mul,hm]
  simp [integral_const]
  change (∫ x, f x^2 ∂μ) ≤ C at he
  linarith

/-- The square-root state moves to first order when both the shift
and the Hilbert--Schmidt bound move to first order. -/
theorem price_small {B d : ℝ} (hb : B^2 ≤ 1/2) (hd : d ≤ 1/2) (h : 0 ≤ d) :
    price B d - 1 ≤ 4 * (B^2+d) := by
  have h₂ : 0 < 1-B^2 := by linarith
  have h₁ : 0 < 1-d := by linarith
  have hw := Real.add_one_le_exp (-(B^2))
  rw [Real.exp_neg] at hw
  have he : Real.exp (B^2) * (1-B^2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left (show 1-B^2 ≤ (Real.exp (B^2))⁻¹ by linarith)
      (Real.exp_pos _).le).trans_eq (mul_inv_cancel₀ (Real.exp_pos _).ne')
  unfold price
  rw [sub_le_iff_le_add,div_le_iff₀ h₁]
  apply le_of_mul_le_mul_right _ h₂
  have hi : 1/4 ≤ (1-d)*(1-B^2) := by
    nlinarith [mul_nonneg (show 0 ≤ 1/2-d by linarith) (show 0 ≤ 1/2-B^2 by linarith)]
  nlinarith only [he,mul_nonneg h (sq_nonneg B),
    mul_le_mul_of_nonneg_left hi (add_nonneg (sq_nonneg B) h)]

#print axioms price_small
#print axioms Dual.square
#print axioms Dual.hellinger
end ADM.MovingGauge
