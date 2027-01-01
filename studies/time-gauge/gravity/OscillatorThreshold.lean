import OscillatorTangent

/-! # Exact positivity criterion detected with three bounded Weyl operators -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


private def testsX : Fin 3 → R := ![0,1,0]
private def testsY : Fin 3 → R := ![0,0,1]
private def coeff (a b : ℝ) : Fin 3 → ℂ :=
  ![-(a:ℂ) - Complex.I*b, a, Complex.I*b]

private theorem three (κ s a b : ℝ) :
    (∑ i, ∑ j, conj (coeff a b i) * coeff a b j *
      tilt κ s (testsX i) (testsY i) (testsX j) (testsY j)) =
      ((s * a^2 + s * κ * b^2 - a*b:ℝ) : ℂ) := by
  have e : B 1 1 = 1 := by rw [B,one_mul,avg_one,Complex.ofReal_one]
  simp [Fin.sum_univ_three,testsX,testsY,coeff,tilt,symp,B_zero,B_zero_left,e,
    B_neg,B_neg_left]
  linear_combination ((a:ℂ)*b - s*κ*(b:ℂ)^2) * Complex.I_sq

theorem Positive.quadratic {κ s : ℝ} (h : Positive κ s) (a b : ℝ) :
    0 ≤ s * a^2 + s * κ * b^2 - a*b := by
  have hc : ∑ i, coeff a b i = 0 := by simp [Fin.sum_univ_three,coeff]; ring
  have ht := h.tangent testsX testsY (coeff a b) hc
  rwa [three,Complex.ofReal_re] at ht

theorem Positive.strict {κ s : ℝ} (h : Positive κ s) : 0 < κ := by
  have hs : 0 ≤ s := by simpa using h.quadratic 1 0
  by_contra! hk
  have e := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs hk)
    (sq_nonneg (s+1))
  linarith [h.quadratic 1 (s+1)]

theorem Positive.bound {κ s : ℝ} (h : Positive κ s) {m : ℝ} (hm : 0 < m) (he : m^2 = κ) :
    floorVariance m ≤ s := by
  have e := h.quadratic m 1
  rw [←he] at e
  rw [floorVariance,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hm
  linarith

/-- Sufficiency uses the continuum HalfFock representation. Necessity
already follows from the three tests 1, exp(i t Q₁), exp(i t P₁). -/
theorem positive_iff (κ s : ℝ) :
    Positive κ s ↔ 0 < κ ∧ floorVariance (Real.sqrt κ) ≤ s := by
  refine ⟨fun h => ⟨h.strict,h.bound (Real.sqrt_pos.mpr h.strict)
    (Real.sq_sqrt h.strict.le)⟩,fun ⟨hk,hs⟩ => ?_⟩
  intro f g
  have ht := positive (Real.sqrt_pos.mpr hk) hs f g
  rwa [Real.sq_sqrt hk.le] at ht

theorem excluded {κ : ℝ} (hk : κ ≤ 0) (s : ℝ) : ¬Positive κ s :=
  fun h => hk.not_gt h.strict

#print axioms Positive.quadratic
#print axioms positive_iff
#print axioms excluded
end ADM.Quantum.HalfFock.Oscillator
