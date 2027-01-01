import OscillatorMixLimit

/-! # The weighted uncertainty inequality -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


variable {κ t : ℝ} {μ : Measure ℝ≥0} [IsProbabilityMeasure μ]

theorem Valid.tangent (h : Valid κ μ) (hk : 0 ≤ κ) (ht : 0 < t)
    {ι : Type} [Fintype ι] (a b : ι → ℝ) (c : ι → ℂ) (hz : ∑ i, c i = 0) :
    0 ≤ (∫ s : ℝ≥0, (weight t s:ℂ) * ∑ i, ∑ j, conj (c i)*c j*
      tilt κ s (dir (a i)) (dir (b i)) (dir (a j)) (dir (b j)) ∂μ).re := by
  let D (i j : ι) (s : ℝ≥0) := tilt κ s (dir (a i)) (dir (b i)) (dir (a j)) (dir (b j))
  let d (i j : ι) (s : ℝ≥0) := conj (c i)*c j*((weight t s:ℂ)*D i j s)
  let w : ℂ := ∫ s : ℝ≥0, (weight t s:ℂ) ∂μ
  let V (x : ℝ) (i j : ι) := conj (c i)*c j*
    (x⁻¹ • (entry κ μ t x (a i) (b i) (a j) (b j) - w))
  have hi (i j : ι) : Integrable (d i j) μ :=
    (integrable_tilt ht κ _ _ _ _).const_mul _
  have hd (i j : ι) : Tendsto (fun x => V x i j) (𝓝[>] 0) (𝓝 (∫ s, d i j s ∂μ)) := by
    unfold d
    rw [integral_const_mul]
    refine tendsto_const_nhds.mul (damp_derivative ht (D i j) ?_
      (fun s => tilt_nonpos hk s _ _ _ _) (integrable_tilt ht κ _ _ _ _))
    unfold D tilt
    fun_prop
  have he : (∫ s : ℝ≥0, (weight t s:ℂ) * ∑ i, ∑ j, conj (c i)*c j*D i j s ∂μ) =
      ∑ i, ∑ j, ∫ s, d i j s ∂μ := by
    have hi' (i : ι) := integrable_finset_sum Finset.univ (fun j _ => hi i j)
    have hrow (i : ι) : (∑ j, ∫ s, d i j s ∂μ) = ∫ s, ∑ j, d i j s ∂μ :=
      (integral_finset_sum Finset.univ (fun j _ => hi i j)).symm
    simp_rw [hrow]
    rw [←integral_finset_sum Finset.univ (fun i _ => hi' i)]
    apply integral_congr_ae
    refine Eventually.of_forall fun s => ?_
    simp only [Finset.mul_sum,d]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  change 0 ≤ (∫ s : ℝ≥0, (weight t s:ℂ)*∑ i, ∑ j, conj (c i)*c j*D i j s ∂μ).re
  rw [he]
  have hh : Tendsto (fun x => ∑ i, ∑ j, V x i j) (𝓝[>] 0) (𝓝 (∑ i, ∑ j, ∫ s, d i j s ∂μ)) :=
    tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => hd i j
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hh)
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  change 0 ≤ (∑ i, ∑ j, V x i j).re
  have he' : ∑ i, ∑ j, V x i j =
      x⁻¹ • ∑ i, ∑ j, conj (c i)*c j*entry κ μ t x (a i) (b i) (a j) (b j) := by
    simp only [V,mul_smul_comm,←Finset.smul_sum,mul_sub,Finset.sum_sub_distrib,
      ←Finset.sum_mul,←Finset.mul_sum,hz,mul_zero,zero_mul,sub_zero]
  rw [he',Complex.smul_re,smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hx.le) (h.weighted ht hx.le a b c)

private def tx : Fin 3 → ℝ := ![0,1,0]
private def ty : Fin 3 → ℝ := ![0,0,1]
private def coeff (a b : ℝ) : Fin 3 → ℂ :=
  ![-(a:ℂ)-Complex.I*b,a,Complex.I*b]

private theorem packet (κ s a b : ℝ) :
    (∑ i, ∑ j, conj (coeff a b i) * coeff a b j *
      tilt κ s (dir (tx i)) (dir (ty i)) (dir (tx j)) (dir (ty j))) =
      ((s*a^2 + s*κ*b^2 - a*b:ℝ) : ℂ) := by
  simp [Fin.sum_univ_three,tx,ty,coeff,dir,tilt,symp,B_zero,B_zero_left,Moments.axis_unit,
    B_neg,B_neg_left]
  linear_combination ((a:ℂ)*b - s*κ*(b:ℂ)^2) * Complex.I_sq

theorem Valid.uncertainty (h : Valid κ μ) (hk : 0 ≤ κ) (ht : 0 < t) (a b : ℝ) :
    0 ≤ ∫ s : ℝ≥0, weight t s * ((s:ℝ)*a^2 + (s:ℝ)*κ*b^2 - a*b) ∂μ := by
  have hc : ∑ i, coeff a b i = 0 := by simp [Fin.sum_univ_three,coeff]; ring
  have he := h.tangent hk ht tx ty (coeff a b) hc
  simp only [packet,←Complex.ofReal_mul,integral_complex_ofReal,Complex.ofReal_re] at he
  exact he

#print axioms Valid.tangent
#print axioms Valid.uncertainty
end ADM.Quantum.HalfFock.Oscillator.Mix
