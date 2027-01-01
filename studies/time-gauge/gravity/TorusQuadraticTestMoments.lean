import TorusQuadraticTestPowers

/-! # The saturation test is orthogonal to a scalar compression -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Quadrature
open Filter MeasureTheory Set
open scoped Topology Real ContDiff BigOperators ComplexConjugate InnerProductSpace ENNReal
set_option synthInstance.maxHeartbeats 245000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
namespace Scale
open Signal.Gaussian (avg avg_real)

private theorem im_square (x : ℂ) : (x.im : ℂ)^2 = - (x - conj x)^2/4 := by
  rw [Complex.sub_conj,mul_pow,Complex.I_sq,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem expand (A B : ℝ) (i : AllMode) (f : Labels → ℝ) :
    (fun z => ((scaleTest A B (Y i z) * f z : ℝ) : ℂ)) =
    ((A:ℂ)/4) • ((2:ℂ) • power i f 1 1 - power i f 2 0 - power i f 0 2 -
      (2:ℂ) • power i f 0 0) +
    ((B:ℂ)/16) • (power i f 4 0 - (4:ℂ) • power i f 3 1 + (6:ℂ) • power i f 2 2 -
      (4:ℂ) • power i f 1 3 + power i f 0 4 - (12:ℂ) • power i f 0 0) := by
  funext z
  simp only [scaleTest,Y,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_pow,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,power]
  rw [show ((z i).im : ℂ)^4 = (((z i).im : ℂ)^2)^2 by ring,im_square]
  ring

theorem scalar_zero (A B : ℝ) (i : AllMode) (f : Labels → ℝ) (hf : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) {r : ℂ} (hr : ScalarBlock i f r) :
    (∫ z, scaleTest A B (Y i z)*f z ∂law AllMode) = 0 := by
  rw [← Complex.ofReal_eq_zero,← avg_real (scaleTest_bounded_mul A B i hf hC),expand]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  simp (disch := decide) only [power_scalar i f hf hC hr]
  norm_num [Nat.factorial]
  right
  ring

end Scale

theorem scaleTest_zero (A B : ℝ) (i : AllMode) :
    (∫ z, scaleTest A B (Y i z) ∂law AllMode) = 0 := by
  have h : Scale.ScalarBlock i (fun _ => 1) 1 := by
    intro n k _ _
    simp only [matrix_one,Scale.occ_iff]
  simpa only [mul_one] using Scale.scalar_zero A B i _ measurable_const
    (C := 1) (fun _ => le_of_eq abs_one) h

#print axioms Scale.scalar_zero
#print axioms scaleTest_zero
end ADM.Quantum.AntiWick.Infinite.Quadrature
