import OscillatorMixSupport

/-! # Excluding inverted oscillators for honest variance mixtures -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


variable {κ : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]

/-- For κ < 0 these integrals need not exist. The zero convention for
the Bochner integral of a nonintegrable function is not a mixture. -/
def Defined (κ : ℝ) (μ : Measure ℝ≥0) :=
  ∀ f g, Integrable (fun s : ℝ≥0 => chi κ s f g) μ

theorem defined (hk : 0 ≤ κ) : Defined κ μ := by
  intro f g
  have e := integrable_kernel (μ:=μ) hk 0 0 f g
  simpa only [twisted,symp,B_zero_left,sub_self,mul_zero,zero_div,Complex.exp_zero,
    one_mul,sub_zero] using e

theorem diagonal (κ : ℝ) (f g : R) : kernel κ μ f g f g = 1 := by
  rw [kernel_char,symp,B_symm,sub_self,sub_self,sub_self,normalized,mul_zero,
    zero_div,Complex.exp_zero,one_mul]

def excess (κ : ℝ) (s : ℝ≥0) := Real.exp (-(s:ℝ)*κ/2)

theorem excess_chi (κ : ℝ) (s : ℝ≥0) :
    chi κ s 0 1 = (excess κ s:ℂ) := by
  rw [chi,B_zero,zero_add,B,one_mul,avg_one,Complex.ofReal_one,mul_one,excess]
  push_cast
  rfl

theorem excess_bound (h : Valid κ μ) : ∫ s, excess κ s ∂μ ≤ 1 := by
  have e : kernel κ μ 0 0 0 1 = Complex.ofReal (∫ s, excess κ s ∂μ) := by
    simp only [kernel_char,symp,B_zero_left,sub_self,mul_zero,zero_div,
      Complex.exp_zero,one_mul,sub_zero,char,excess_chi,integral_complex_ofReal]
  have g : kernel κ μ 0 1 0 0 = kernel κ μ 0 0 0 1 := by
    simp only [kernel_char,symp,B_zero_left,B_zero,sub_self,zero_sub,sub_zero,char,chi,
      B_neg_left,B_neg,neg_neg]
  have ht := h (fun _ : Fin 2 => 0) ![0,1] Finset.univ ![1,-1]
  simp [Fin.sum_univ_two,g,e,diagonal] at ht
  linarith

theorem nonnegative (d : Defined κ μ) (h : Valid κ μ) : 0 ≤ κ := by
  by_contra! hn
  have hi : Integrable (excess κ) μ := by
    have hi := (d 0 1).re
    simpa only [excess_chi,Complex.ofReal_re] using hi
  have he (s : ℝ≥0) : 0 ≤ excess κ s - 1 := by
    rw [sub_nonneg,excess,Real.one_le_exp_iff]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr s.property) hn.le)
      (by norm_num)
  have hz : ∀ᵐ s : ℝ≥0 ∂μ, (s:ℝ) = 0 := by
    have hu : (∫ s, excess κ s - 1 ∂μ) = 0 := by
      refine le_antisymm ?_ (integral_nonneg he)
      rw [integral_sub hi (integrable_const _)]
      simpa using sub_nonpos.mpr (excess_bound h)
    have ha := (integral_eq_zero_iff_of_nonneg he (hi.sub (integrable_const _))).mp hu
    filter_upwards [ha] with s hs
    change excess κ s - 1 = 0 at hs
    rw [sub_eq_zero,excess,Real.exp_eq_one_iff,div_eq_zero_iff] at hs
    rcases hs with h|h
    · exact neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn.ne)
    · norm_num at h
  apply massless (μ:=μ)
  intro ι f g S c
  have hk (i j : ι) : kernel 0 μ (f i) (g i) (f j) (g j) = kernel κ μ (f i) (g i) (f j) (g j) := by
    apply integral_congr_ae
    filter_upwards [hz] with s hs
    simp only [twisted,chi,hs,Complex.ofReal_zero,neg_zero,zero_mul]
  simp_rw [hk]
  exact h f g S c

/-- Full classification for continuum Weyl mixtures. No finite
moment assumption, finite support or moment determinacy is needed. -/
theorem classification (κ : ℝ) (μ : Measure ℝ≥0) [IsProbabilityMeasure μ] :
    Defined κ μ ∧ Valid κ μ ↔
      0 < κ ∧ ∀ᵐ s : ℝ≥0 ∂μ, floorVariance (Real.sqrt κ) ≤ s := by
  constructor
  · rintro ⟨d,h⟩
    exact (valid_iff (nonnegative d h)).mp h
  · rintro ⟨hp,hs⟩
    exact ⟨defined hp.le,sufficient hp hs⟩

#print axioms excess_bound
#print axioms nonnegative
#print axioms classification
end ADM.Quantum.HalfFock.Oscillator.Mix
