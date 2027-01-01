import HJSampleProduct

/-! # The unnormalized Gaussian likelihood for a wider coordinate

Removing the factor 1/r leaves a measurable likelihood at least one.
Its exact integral on each measurable set is r times the wider law.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
namespace ADM.Quantum.HJ.Sample.Squeeze
set_option maxHeartbeats 620000

def weight (r x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp ((x^2 - (r⁻¹*x)^2)/2))

theorem measurable_weight (r : ℝ) : Measurable (weight r) := by
  unfold weight
  fun_prop

theorem one_le_weight {r : ℝ} (hr : 1 ≤ r) (x : ℝ) : 1 ≤ weight r x := by
  have ht : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hn : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith)
  have h : (r⁻¹*x)^2 ≤ x^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  rw [weight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by linarith))

/-- Equality of densities, including the normalizing factor. -/
theorem weighted_pdf {r : ℝ} (hr : 1 ≤ r) (x : ℝ) :
    gaussianPDF 0 1 x * weight r x =
      ENNReal.ofReal r * gaussianPDF 0 ⟨r^2,sq_nonneg _⟩ x := by
  have hpos : 0 < r := by linarith
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hpos.ne' x
  rw [mul_zero, mul_one, abs_of_pos hpos] at h
  rw [gaussianPDF, weight, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    ← ENNReal.ofReal_mul hpos.le, ← h]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem weighted_coordinate {r : ℝ} (hr : 1 ≤ r) :
    (gaussianReal 0 1).withDensity (weight r) =
      ENNReal.ofReal r • gaussianReal 0 ⟨r^2,sq_nonneg _⟩ := by
  have hn : (⟨r^2,sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    have hpos : 0 < r := by linarith
    exact fun e => (pow_ne_zero 2 hpos.ne') (congrArg (fun z : ℝ≥0 => (z:ℝ)) e)
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ hn,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_weight _),
    ← withDensity_smul _ (measurable_gaussianPDF _ _)]
  congr 1
  exact funext (weighted_pdf hr)

#print axioms measurable_weight
#print axioms one_le_weight
#print axioms weighted_pdf
#print axioms weighted_coordinate
end ADM.Quantum.HJ.Sample.Squeeze
