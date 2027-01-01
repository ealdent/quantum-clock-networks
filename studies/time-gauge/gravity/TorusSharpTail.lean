import TorusSharpLower

/-! # An endpoint approached with a Gaussian deficit -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter MeasureTheory Set
open scoped Real
open Real (exp)
set_option maxHeartbeats 920000

variable {F : ℝ → ℝ} {B α t x : ℝ}

/-- Here the Gaussian is a wave amplitude. Its square has variance one. -/
theorem density_at (x : ℝ) : gauss x ^ 2 = gauss 0 ^ 2 * exp (-(x^2)/2) := by
  have h : gauss x = gauss 0 * exp (-(x^2)/4) := by simp [gauss]
  rw [h,mul_pow,sq (exp _),← Real.exp_add,show -(x^2)/4 + -(x^2)/4 = -(x^2)/2 by ring]

/-- A point with a sufficiently small deficit retains at least half its
contribution at every power up to the given real cutoff. -/
theorem tail_power {f u : ℝ} {n : ℕ} (hB : 0 < B) (hf : 0 ≤ f)
    (he : 1 - f ≤ B * exp (-u)) (hn : (n:ℝ) ≤ exp u / (2*B)) :
    1/2 ≤ f ^ n := by
  have h₀ := (le_div_iff₀ (by positivity : 0 < 2*B)).mp hn
  have h₁ : (n:ℝ)*(1-f) ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)).trans
    rw [Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [h₀]
  exact le_trans (by linarith only [h₁])
    (one_add_mul_sub_le_pow (show -1 ≤ f by linarith only [hf]) n)

private theorem strip_lower (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hB : 0 < B) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (he : ∀ x, t ≤ x → 1 - F x ≤ B * exp (-(α*x^2)))
    {n : ℕ} (hn : (n:ℝ) ≤ exp (α*t^2) / (2*B)) :
    (1/2:ℝ) * (gauss 0 ^ 2 * exp (-((t+1)^2)/2)) ≤ ∫ x : ℝ, F x ^ n * gauss x ^ 2 := by
  have hi := integrable_power hF h0 h1 n
  have hlow (x : ℝ) (hx : x ∈ Icc t (t+1)) :
      (1/2:ℝ) * (gauss 0 ^ 2 * exp (-((t+1)^2)/2)) ≤ F x ^ n * gauss x ^ 2 := by
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hx.1 2) hα
    have hnx := hn.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hb) (by positivity))
    have hp := tail_power hB (h0 x) (he x hx.1) hnx
    rw [density_at x]
    refine mul_le_mul hp (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _))
      (by positivity) (pow_nonneg (h0 x) _)
    linarith only [pow_le_pow_left₀ (ht.trans hx.1) hx.2 2]
  have hm := (setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne hlow
    hi.integrableOn).trans (setIntegral_le_integral hi (Eventually.of_forall
      (fun x => mul_nonneg (pow_nonneg (h0 x) n) (sq_nonneg _))))
  rwa [Real.volume_real_Icc_of_le (le_add_of_nonneg_right zero_le_one),
    add_sub_cancel_left,mul_one] at hm

/-- Every Gaussian deficit with exponent strictly larger than one quarter
contradicts the uniform inverse-square bound. No peak or monotonicity of F
is required. -/
theorem tail_moments_of_rate (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hα : 1/4 < α)
    (hb : ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, 1 - F t ≤ B * exp (-(α*t^2))) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^2 * (∫ t : ℝ, F t ^ n * gauss t ^ 2) ≤ C := by
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨A,hA⟩ := eventually_atTop.1 hb
  rintro ⟨C,hC⟩
  let c := (1/2:ℝ) * gauss 0 ^ 2 / (2*B)^2
  have hc : 0 < c := by have := gauss_pos 0; unfold c; positivity
  have hd : 0 < 2*α - 1/2 := by linarith only [hα]
  obtain ⟨t,ht,ha,hg,hl⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop A).and ((eventually_ge_atTop (2/(2*α-1/2))).and
      (eventually_gt_atTop (C/c))))).exists
  let R := exp (α*t^2) / (2*B)
  let n := ⌊R⌋₊
  have hr : 0 ≤ R := by unfold R; positivity
  have h₀ := strip_lower hF h0 h1 hB (by linarith only [hα] : 0 ≤ α) ht
    (fun x hx => hA x (ha.trans hx)) (n:=n) (Nat.floor_le hr)
  have hx : t ≤ exp ((α*t^2 + α*t^2) + -((t+1)^2)/2) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hg) ht]
  apply (hC n).not_gt
  calc
    C < c*t := (div_lt_iff₀' hc).mp hl
    _ ≤ c * exp ((α*t^2 + α*t^2) + -((t+1)^2)/2) := mul_le_mul_of_nonneg_left hx hc.le
    _ = R^2 * ((1/2:ℝ) * (gauss 0 ^ 2 * exp (-((t+1)^2)/2))) := by
      rw [Real.exp_add,Real.exp_add]
      unfold c R
      ring
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hr (Nat.lt_floor_add_one R).le 2) h₀
      (by positivity) (sq_nonneg _)

theorem tail_moments (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hb : ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, 1 - F t ≤ B * exp (-(t^2)/3)) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^2 * (∫ t : ℝ, F t ^ n * gauss t ^ 2) ≤ C := by
  apply tail_moments_of_rate hF h0 h1 (by norm_num : (1:ℝ)/4 < 1/3)
  obtain ⟨B,hB,h⟩ := hb
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with t ht
  rwa [show -((1/3:ℝ)*t^2) = -(t^2)/3 by ring]

#print axioms density_at
#print axioms tail_power
#print axioms tail_moments_of_rate
#print axioms tail_moments

end ADM.Quantum.Sharp
