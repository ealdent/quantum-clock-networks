import ModularTime.AreaClockRate

/-! A sharper trace estimate retains coefficient one on the mean
excitation. Truncation at S controls both the discarded probability
and the cost of the retained state. -/
noncomputable section
namespace ModularTime.Gowdy.ClockTrace
open Real Set MeasureTheory Finset
set_option maxHeartbeats 1250000

variable {a k S E D t f c : ℝ}

theorem rescale (hk : 0 ≤ k) (hS : 0 < S) (ha : a ∈ Icc (0:ℝ) 1)
    (hE : 0 < E) (hD : 0 < D) :
    min S k ≤ D*√E*S^(1-expo a) * √(k/E * ((1+k)^a/D^2)) := by
  have hh := (interpolate ha hk hS).trans
    (div_le_div_of_nonneg_right (half_power ha hk).1 (by positivity))
  have he : min S k = S*min 1 (k/S) := by
    rw [mul_min_of_nonneg _ _ hS.le,mul_one,mul_div_cancel₀ _ hS.ne']
  rw [he,div_mul_div_comm,Real.sqrt_div (by positivity),Real.sqrt_mul hE.le,
    Real.sqrt_sq hD.le, Real.rpow_sub hS, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hh hS.le).trans_eq (by field_simp)

theorem speed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : 0 ≤ f) (hu : f ≤ c*√(a*b)) (x y : ℝ) :
    |f*(2*x*y)| ≤ c*(a*x^2 + b*y^2) := by
  rw [abs_mul,abs_of_nonneg hf]
  apply le_trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg ha hb),sq_abs]
  linarith only [sq_nonneg (a*x^2-b*y^2)]

theorem sharp_trace {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : 0 ≤ f) (hu : f ≤ c*√(a*b)) {x y : ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hd : ∀ z, HasDerivAt x (y z) z)
    (ht : t ∈ Icc (0:ℝ) 1) :
    f*(x t)^2 ≤ (∫ z in (0:ℝ)..1, f*(x z)^2) +
      c*((∫ z in (0:ℝ)..1, a*(x z)^2) + ∫ z in (0:ℝ)..1, b*(y z)^2) := by
  let g := fun z => f*(2*x z*y z)
  let u := fun z => c*(a*(x z)^2+b*(y z)^2)
  have hg : Continuous g := by unfold g; fun_prop
  have hw : Continuous u := by unfold u; fun_prop
  have hv (z : ℝ) : HasDerivAt (fun w => f*(x w)^2) (g z) z := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub,pow_one,g] using ((hd z).pow 2).const_mul f
  let B := ∫ z in (0:ℝ)..1, u z
  have hl (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f*(x t)^2-B ≤ f*(x s)^2 := by
    have hh : |f*(x t)^2-f*(x s)^2| ≤ B :=
      motion (f:=fun z => f*(x z)^2) hg hw hv (fun z => speed ha hb hc hf hu _ _) hs ht
    linarith only [(abs_le.mp hh).2]
  have h0 : Continuous (fun z => f*(x z)^2) := by fun_prop
  have h1 : Continuous (fun z => a*(x z)^2) := by fun_prop
  have h2 : Continuous (fun z => b*(y z)^2) := by fun_prop
  have h3 := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    (intervalIntegrable_const (c:=f*(x t)^2-B)) (h0.intervalIntegrable _ _) hl
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at h3
  unfold B u at h3
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)] at h3
  linarith only [h3]

theorem truncated {I : Type*} [Fintype I] {k v e d : I → ℝ}
    (hh : ∀ i, v i*min S (k i) ≤ E*e i + c*(e i+d i))
    (hE : 0 < E) (hc : 0 ≤ c) (hs : 0 < S)
    (hv : ∀ i, 0 ≤ v i) (hk : ∀ i, 0 ≤ k i)
    (he : ∑ i, e i ≤ 1) (hd : ∑ i, d i ≤ 1) :
    (∑ i, if k i ≤ S then v i*k i else 0) ≤ E + 2*c ∧
    (∑ i, if k i ≤ S then 0 else v i) ≤ (E + 2*c)/S := by
  have ht := sum_le_sum (s:=univ) (fun i _ => hh i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib] at ht
  have hu : ∑ i, v i*min S (k i) ≤ E + 2*c := by
    linarith only [ht,mul_le_mul_of_nonneg_left he hE.le,
      mul_le_mul_of_nonneg_left he hc,mul_le_mul_of_nonneg_left hd hc]
  rw [le_div_iff₀ hs,sum_mul]
  constructor
  · apply le_trans _ hu
    apply sum_le_sum
    intro i _
    split_ifs with h
    · rw [min_eq_right h]
    · exact mul_nonneg (hv i) (le_min hs.le (hk i))
  · apply le_trans _ hu
    apply sum_le_sum
    intro i _
    split_ifs with h
    · rw [zero_mul]
      exact mul_nonneg (hv i) (le_min hs.le (hk i))
    · rw [min_eq_left (le_of_not_ge h)]

end ModularTime.Gowdy.ClockTrace
