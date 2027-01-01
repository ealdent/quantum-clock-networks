import TorusChoiceBase

/-! # Exact one-plane matrix and exponentially small tails at fixed physical support -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Choice
open TorusSpace Wheeler Filter Set MeasureTheory
open LatticeCharge (Site)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral ket ket_unit vacuum vacuum_unit End)
open scoped Topology ContDiff Real InnerProductSpace ComplexConjugate ENNReal
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick.Infinite (density density_pos density_integral plane)

/-- Vacuum and first occupation in the selected mode, in that order. -/
def basisPoly (j : Bool) (z : ℂ) : ℂ := if j then z else 1

def entry (a k : ℝ) (j l : Bool) (z : ℂ) : ℂ :=
  basisPoly j z * (gate a (k * z.re) : ℂ) * conj (basisPoly l z)

theorem entry_cont (a k : ℝ) (j l : Bool) : Continuous (entry a k j l) := by
  have h (i : Bool) : Continuous (basisPoly i) := by
    cases i
    · exact continuous_const
    · exact continuous_id'
  exact ((h j).mul (Complex.continuous_ofReal.comp ((gate_smooth a).continuous.comp
    (continuous_const.mul Complex.continuous_re)))).mul (Complex.continuous_conj.comp (h l))

theorem entry_integral (a k : ℝ) (j l : Bool) :
    (∫ z, entry a k j l z ∂plane) = ∫ z, (density z : ℂ) * entry a k j l z := by
  have hm : Measurable (fun z => ENNReal.ofReal (density z)) := by
    apply Measurable.ennreal_ofReal
    unfold density
    fun_prop
  rw [plane,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (density_pos _).le,Complex.real_smul]

private def major (a k : ℝ) (z : ℂ) :=
  2 * Real.exp (-(a/k)^2) * density ((1/2:ℝ) • z)

private theorem major_integral (a k : ℝ) :
    (∫ z, major a k z) = 8 * Real.exp (-(a/k)^2) := by
  unfold major
  rw [integral_const_mul,Measure.integral_comp_smul,density_integral,smul_eq_mul,
    Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  norm_num
  ring

private theorem major_integrable (a k : ℝ) : Integrable (major a k) volume := by
  by_contra hn
  have h := major_integral a k
  rw [integral_undef hn] at h
  exact (show 0 < 8 * Real.exp (-(a/k)^2) by positivity).ne h

private theorem entry_bound (a k : ℝ) (j l : Bool) (z : ℂ) :
    ‖entry a k j l z‖ ≤ 2 * Real.exp (‖z‖^2 / 2) := by
  rw [entry,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gate_nonneg _ _),RCLike.norm_conj]
  calc
    _ ≤ ‖basisPoly j z‖ * 1 * ‖basisPoly l z‖ := by
      gcongr
      exact gate_le _ _
    _ ≤ 1 + ‖z‖^2 := by
      cases j <;> cases l <;> simp only [basisPoly,ite_true,Bool.false_eq_true,ite_false,norm_one]
        <;> nlinarith [sq_nonneg (‖z‖-1)]
    _ ≤ _ := by linarith [Real.add_one_le_exp (‖z‖^2 / 2)]

private theorem entry_major (ha : 0 < a) {k : ℝ} (hk : 0 < k) (j l : Bool) (z : ℂ) :
    ‖(density z : ℂ) * entry a k j l z‖ ≤ major a k z := by
  by_cases h : k * z.re ≤ 2*a
  · simp only [entry,gate_zero h,Complex.ofReal_zero,mul_zero,zero_mul,norm_zero]
    exact mul_nonneg (by positivity) (density_pos _).le
  have e : a/k ≤ ‖z‖/2 := by
    rw [div_le_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_left (Complex.re_le_norm z) hk.le]
  have e' : -(‖z‖^2) + ‖z‖^2/2 ≤ -(a/k)^2 + -((1/2:ℝ)*‖z‖)^2 := by
    nlinarith [pow_le_pow_left₀ (div_pos ha hk).le e 2]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (density_pos _)]
  refine (mul_le_mul_of_nonneg_left (entry_bound a k j l z) (density_pos _).le).trans ?_
  unfold major density
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  calc
    _ = 2 * Real.exp (-(‖z‖^2) + ‖z‖^2/2) / π := by rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (-(a/k)^2 + -((1/2:ℝ)*‖z‖)^2) / π := by
      gcongr
    _ = _ := by rw [Real.exp_add]; ring

theorem entry_small (ha : 0 < a) {k : ℝ} (hk : 0 < k) (j l : Bool) :
    ‖∫ z, entry a k j l z ∂plane‖ ≤ 8 * Real.exp (-(a/k)^2) := by
  rw [entry_integral,← major_integral]
  exact norm_integral_le_of_norm_le (major_integrable a k)
    (ae_of_all _ (entry_major ha hk j l))

theorem entry_positive (ha : 0 < a) {k : ℝ} (hk : 0 < k) :
    0 < (∫ z, entry a k true false z ∂plane).re := by
  let f := fun z : ℂ => (density z : ℂ) * entry a k true false z
  have hc : Continuous f := by
    exact (Complex.continuous_ofReal.comp (show Continuous density by unfold density; fun_prop)).mul
      (entry_cont a k true false)
  have hi : Integrable f volume :=
    (major_integrable a k).mono' hc.aestronglyMeasurable
      (ae_of_all _ (entry_major ha hk true false))
  have re (z : ℂ) : (f z).re = density z * (z.re * gate a (k*z.re)) := by
    simp [f,entry,basisPoly]
  rw [entry_integral]
  change 0 < RCLike.re (∫ z, f z)
  rw [← integral_re hi]
  refine integral_pos_of_integrable_nonneg_nonzero
    (x:=(((2*a+1)/k : ℝ) : ℂ)) (Complex.continuous_re.comp hc) hi.re ?_ ?_
  · intro z
    change 0 ≤ (f z).re
    rw [re]
    by_cases h : k * z.re ≤ 2*a
    · rw [gate_zero h,mul_zero,mul_zero]
    have h' : 0 < z.re := pos_of_mul_pos_right (by linarith : 0 < k * z.re) hk.le
    exact mul_nonneg (density_pos _).le (mul_nonneg h'.le (gate_nonneg _ _))
  · change (f _).re ≠ 0
    rw [re,Complex.ofReal_re,mul_div_cancel₀ _ hk.ne',gate_one]
    exact (mul_pos (density_pos _) (by positivity)).ne'

#print axioms entry_integral
#print axioms entry_small
#print axioms entry_positive

end ADM.Quantum.TorusAtlas.Clip.Choice
