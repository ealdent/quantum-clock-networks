import ModularTime.AreaGridRemainder

/-! Explicit integration of the remainder bound for any finite grid. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Grid
open Real MeasureTheory Set
set_option maxHeartbeats 1250000

def first (n : ℕ) (r : ℝ) := (r^n/(n+1:ℝ)-r^(n+1)/(n+2:ℝ))/2

def second (n : ℕ) (r : ℝ) :=
  (r^(n+1)/(n+1:ℝ)^2-r^(n+2)/(n+2:ℝ)^2)/2

theorem monomial (k : ℕ) (r : ℝ) :
    HasDerivAt (fun t => t^(k+1)/(k+1:ℝ)) (r^k) r := by
  convert (hasDerivAt_pow (k+1) r).div_const (k+1:ℝ) using 1
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp

variable {B : ℝ}

theorem weight_first (n : ℕ) (hB : 0 ≤ B) :
    (∫ r in Ioc 0 B, weight n r) = B * first n B := by
  let g := fun t : ℝ => (t^(n+1)/(n+1:ℝ)-t^(n+2)/(n+2:ℝ))/2
  have hd (r : ℝ) : HasDerivAt g (weight n r) r := by
    have h := ((monomial n r).sub (monomial (n+1) r)).div_const 2
    rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1=n+2 by ring] at h
    convert h using 1
    unfold weight
    ring
  rw [primitive (g := g) hB (fun r _ => hd r) (by unfold weight; fun_prop)]
  simp only [g,zero_pow (Nat.succ_ne_zero _),zero_div,sub_zero,first]
  ring

theorem first_second (n : ℕ) (hB : 0 ≤ B) :
    (∫ r in Ioc 0 B, first n r) = second n B := by
  have hd (r : ℝ) : HasDerivAt (second n) (first n r) r := by
    have h := (((monomial n r).div_const (n+1:ℝ)).sub
      ((monomial (n+1) r).div_const (n+2:ℝ))).div_const 2
    rw [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1=n+2 by ring] at h
    convert h using 1
    ext t
    unfold second
    simp only [Pi.sub_apply]
    field_simp
  rw [primitive (g := second n) hB (fun r _ => hd r) (by unfold first; fun_prop)]
  simp [second]

theorem second_pos (n : ℕ) : 0 < second n 1 := by
  rw [second,one_pow,one_pow]
  exact div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity)
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) n]))) (by norm_num)

theorem integrate_gain {m : ℕ} [NeZero m] {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {K : ℝ → ℝ → ℝ}
    {C : ℝ} {W : ℝ → ℝ} {z : ℝ} (hf : Measurable f)
    (hK : Measurable (Function.uncurry K))
    (hc : ∀ r ∈ Ioc (0:ℝ) B, ∀ t, |K r t| ≤ C)
    (hw : Continuous W)
    (hb : ∀ r ∈ Ioc (0:ℝ) B, (∫ j, K r (center m j.val) ∂uniform m) + W r*z ≤
      ∫ x, K r (f x) ∂μ) :
    (∫ j, ∫ r in Ioc 0 B, K r (center m j.val) ∂volume ∂uniform m) +
      (∫ r in Ioc 0 B, W r)*z ≤ ∫ x, ∫ r in Ioc 0 B, K r (f x) ∂volume ∂μ := by
  have h1 := kernel_product (μ := uniform m) (f := fun j => center m j.val)
    (measurable_of_finite _) hK hc
  have h2 := kernel_product (μ := μ) hf hK hc
  have h3 : Integrable (fun r => W r*z) (volume.restrict (Ioc (0:ℝ) B)) :=
    (hw.mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h4 : Integrable (fun r => ∫ j, K r (center m j.val) ∂uniform m)
      (volume.restrict (Ioc 0 B)) := h1.integral_prod_left
  rw [← integral_integral_swap h1,← integral_integral_swap h2,← integral_mul_const,
    ← integral_add h4 h3]
  exact setIntegral_mono_on (h4.add h3) h2.integral_prod_left
    measurableSet_Ioc hb

end ModularTime.Gowdy.HistoryReader.Grid
