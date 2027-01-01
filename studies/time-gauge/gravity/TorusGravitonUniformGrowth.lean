import TorusGravitonLocal

/-! # Frequency dependence of the two-mode symbol remainder -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open LatticeCharge (Site idx)
open LatticeAtlas (envelope component_bound)
open TensorForm (K K_ge_one)
open Real (exp)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {a : ℝ}

/-- Taking the fourth root of the inverse clipping radius costs at most
one exponential in the site frequency, up to the fixed window factor. -/
theorem uniform_clip_radius (ha : 0 < a) (i : Site) :
    (2 / (a * envelope (idx i 0))) ^ ((1:ℝ)/4) ≤
      (2 / a) ^ ((1:ℝ)/4) * exp (siteFreq i) := by
  have hl (j : TensorForm.Index) : LatticeAtlas.length j ≤ 3 * K j := by
    rw [LatticeAtlas.length,Fin.sum_univ_three]
    linarith only [component_bound j 0,component_bound j 1,component_bound j 2]
  rw [div_mul_eq_div_div, envelope, Real.exp_neg, div_inv_eq_mul,
    Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,siteFreq]
  linarith only [hl (idx i 0)]

theorem uniform_multiplier (s : ℝ) (i : Site) :
    multiplier s i ≤ 4 * allowance s * siteFreq i := by
  have h : Matched s (frame s) := fun _ => rfl
  obtain ⟨h₁,h₂⟩ := width_range h (idx i 0)
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  change 2 * (allowance s * siteFreq i + allowance s * siteFreq i) = _
  ring

theorem uniform_multiplier_power (s : ℝ) (i : Site) :
    multiplier s i ^ ((9:ℝ)/4) ≤ (4 * allowance s) ^ ((9:ℝ)/4) * siteFreq i ^ 3 := by
  have ha := allowance_positive s
  have hk : 1 ≤ siteFreq i := K_ge_one _
  refine (Real.rpow_le_rpow (multiplier_pos s i).le (uniform_multiplier s i)
    (by norm_num : (0:ℝ) ≤ 9/4)).trans ?_
  rw [Real.mul_rpow (by positivity) (siteFreq_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Real.rpow_le_rpow_of_exponent_le hk
    (by norm_num : (9:ℝ)/4 ≤ ↑(3:ℕ))).trans_eq (Real.rpow_natCast _ _)

theorem uniform_clip_rate (s a c : ℝ) (i : Site) :
    clipRate s a c i ≤ |(-4/c)| * (exp (s+a)/4 + exp (-3*(s-a))) * siteFreq i ^ 2 := by
  have hk : 1 ≤ siteFreq i := K_ge_one _
  rw [clipRate,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact add_le_add (by apply le_of_eq; ring)
    (le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ hk))

/-- All dependence on the site is bounded by a single exponential with
a fixed exponent. The increment constant M is chosen before the site. -/
theorem uniform_symbol_growth (s c : ℝ) (ha : 0 < a) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ (0:ℝ), ∀ i : Site, increase s a c i M + interaction s a i M ≤
      C * exp (2 * siteFreq i) := by
  let W := 4 * allowance s
  let P := W ^ ((9:ℝ)/4)
  let B := |(-4/c)| * (exp (s+a)/4 + exp (-3*(s-a)))
  let R := (2/a) ^ ((1:ℝ)/4)
  let T := timeBudget s a ^ ((5:ℝ)/8)
  let D := M * P + B * R * P + M * T * W
  have hw : 0 ≤ W := mul_nonneg (by norm_num) (allowance_positive s).le
  have hp : 0 ≤ P := Real.rpow_nonneg hw _
  have hb : 0 ≤ B := by unfold B; positivity
  have hr : 0 ≤ R := by unfold R; positivity
  have ht : 0 ≤ T := Real.rpow_nonneg (timeBudget_pos _ _).le _
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D * (Nat.factorial 5:ℝ),by positivity,fun i => ?_⟩
  let k := siteFreq i
  let X := k ^ 5 * exp k
  have hk : 1 ≤ k := K_ge_one _
  have hk' : 0 < k := siteFreq_pos i
  have hx : k ^ 5 ≤ X := le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hk'.le)
  have h₁ : multiplier s i ≤ W * X := (uniform_multiplier s i).trans
    (mul_le_mul_of_nonneg_left ((le_self_pow₀ hk (by decide : (5:ℕ) ≠ 0)).trans hx) hw)
  have h₃ : multiplier s i ^ ((9:ℝ)/4) ≤ P * X := (uniform_multiplier_power s i).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hk (by decide : (3:ℕ) ≤ 5)).trans hx) hp)
  have hclip : clipCost s a c i ≤ B * R * P * X := by
    have he := LatticeAtlas.envelope_pos (idx i 0)
    have hm := multiplier_pos s i
    have hrate : clipRate s a c i ≤ B * k ^ 2 := uniform_clip_rate s a c i
    have hrad : (2 / (a * envelope (idx i 0))) ^ ((1:ℝ)/4) ≤ R * exp k :=
      uniform_clip_radius ha i
    have hmul : multiplier s i ^ ((9:ℝ)/4) ≤ P * k ^ 3 := uniform_multiplier_power s i
    refine (mul_le_mul (mul_le_mul hrate hrad (by positivity) (by positivity)) hmul
      (by positivity) (by positivity)).trans_eq ?_
    unfold X
    ring
  have h₅ : k ^ 5 ≤ (Nat.factorial 5:ℝ) * exp k :=
    (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp k hk'.le 5)
  have hX : X ≤ (Nat.factorial 5:ℝ) * exp (2 * k) := by
    rw [two_mul,Real.exp_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₅ (Real.exp_pos _).le
  calc
    _ ≤ M * (P * X) + B * R * P * X + M * T * (W * X) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₃ hM) hclip)
        (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hM ht))
    _ = D * X := by unfold D; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hX hd).trans_eq (mul_assoc _ _ _).symm

#print axioms uniform_clip_radius
#print axioms uniform_multiplier
#print axioms uniform_multiplier_power
#print axioms uniform_clip_rate
#print axioms uniform_symbol_growth

end ADM.Quantum.Osgood.Pair
