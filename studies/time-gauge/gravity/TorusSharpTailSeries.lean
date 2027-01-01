import TorusSharpTail
import TorusSharpBoundSeries

/-! # The critical Gaussian endpoint via a finite geometric test -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter MeasureTheory Set
open scoped Real
open Real (exp)
set_option maxHeartbeats 920000

variable {F : ℝ → ℝ} {B α t x : ℝ}

private theorem triangle (n : ℕ) :
    ((n:ℝ)+1)^2/4 ≤ ∑ k ∈ Finset.range (n+1), ((k:ℝ)+1) * (1/2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith only [ih]

/-- On the critical tail the weighted moment density of a long enough
finite polynomial has a positive lower bound independent of the location. -/
theorem critical_density (hB : 0 < B) (hf : 0 ≤ F x)
    (he : 1-F x ≤ B * exp (-(x^2/4))) {N : ℕ} (hN : exp (x^2/4) / (2*B) < (N:ℝ)) :
    gauss 0 ^ 2 / (16 * B^2) ≤
      ∑ k ∈ Finset.range N, ((k:ℝ)+1) * (F x ^ k * gauss x ^ 2) := by
  let R := exp (x^2/4) / (2*B)
  let n := ⌊R⌋₊
  have hr : 0 ≤ R := by unfold R; positivity
  have hn : (n:ℝ) ≤ R := Nat.floor_le hr
  have hl : n < N := by exact_mod_cast (hn.trans_lt hN)
  have hh : ∀ k ∈ Finset.range (n+1), (1/2:ℝ) ≤ F x ^ k := by
    intro k hk
    exact tail_power hB hf he ((Nat.cast_le.mpr (Nat.le_of_lt_succ
      (Finset.mem_range.mp hk))).trans hn)
  have h₁ : gauss 0 ^ 2 / (16 * B^2) = R^2/4 * gauss x ^ 2 := by
    rw [density_at x]
    unfold R
    rw [div_pow,sq (exp _),← Real.exp_add]
    have hx : exp (x^2/4 + x^2/4) * exp (-(x^2)/2) = 1 := by
      rw [← Real.exp_add,show x^2/4 + x^2/4 + -(x^2)/2 = 0 by ring,Real.exp_zero]
    calc
      _ = gauss 0 ^ 2 / (16 * B^2) * (exp (x^2/4 + x^2/4) * exp (-(x^2)/2)) := by
        rw [hx,mul_one]
      _ = _ := by ring
  rw [h₁]
  calc
    _ ≤ (∑ k ∈ Finset.range (n+1), ((k:ℝ)+1) * (1/2)) * gauss x ^ 2 :=
      mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right (pow_le_pow_left₀ hr (Nat.lt_floor_add_one R).le 2)
          (by norm_num)).trans (triangle n)) (sq_nonneg _)
    _ ≤ ∑ k ∈ Finset.range (n+1), ((k:ℝ)+1) * (F x ^ k * gauss x ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hh k hk)
        (sq_nonneg _)) (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hl)
      (fun _ _ _ => by positivity)

/-- Even at the critical exponent, the weighted moments fail to be summable.
Only finite sums pass through the integral. -/
theorem tail_series (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hb : ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, 1-F t ≤ B * exp (-(t^2)/4)) :
    ¬ Summable (fun n : ℕ => ((n:ℝ)+1) * (∫ t : ℝ, F t ^ n * gauss t ^ 2)) := by
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨A,hA⟩ := eventually_atTop.1 hb
  intro hs
  let c := gauss 0 ^ 2 / (16 * B^2)
  have hc : 0 < c := by have := gauss_pos 0; unfold c; positivity
  let f := fun n : ℕ => ((n:ℝ)+1) * (∫ t : ℝ, F t ^ n * gauss t ^ 2)
  let C := ∑' n, f n
  let r := max A 0
  let w := (|C| + 1) / c
  have hw : 0 < w := by unfold w; positivity
  have hlarge : C < c*w := by
    rw [show c*w = |C|+1 from mul_div_cancel₀ _ hc.ne']
    exact (le_abs_self _).trans_lt (lt_add_one _)
  obtain ⟨N,hN⟩ := exists_nat_gt (exp ((r+w)^2/4) / (2*B))
  let g (k : ℕ) (x : ℝ) := ((k:ℝ)+1) * (F x ^ k * gauss x ^ 2)
  have hi (k : ℕ) (_ : k ∈ Finset.range N) : Integrable (g k) :=
    (integrable_power hF h0 h1 k).const_mul _
  have hp (k : ℕ) (x : ℝ) : 0 ≤ g k x := by
    have := h0 x
    unfold g
    positivity
  have hlow (x : ℝ) (hx : x ∈ Icc r (r+w)) : c ≤ ∑ k ∈ Finset.range N, g k x := by
    have h₀ : 0 ≤ x := (le_max_right _ _).trans hx.1
    apply critical_density hB (h0 x) (F:=F)
    · rw [← neg_div]
      exact hA x ((le_max_left _ _).trans hx.1)
    · exact lt_of_le_of_lt (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ h₀ hx.2 2)
          (by norm_num))) (by positivity)) hN
  have hsum := integrable_finset_sum _ hi
  have hm := (setIntegral_ge_of_const_le measurableSet_Icc measure_Icc_lt_top.ne hlow
    hsum.integrableOn).trans (setIntegral_le_integral hsum (Eventually.of_forall
      (fun x => Finset.sum_nonneg fun k _ => hp k x)))
  rw [Real.volume_real_Icc_of_le (le_add_of_nonneg_right hw.le),add_sub_cancel_left,
    integral_finset_sum _ hi] at hm
  apply hlarge.not_ge
  apply hm.trans
  simp only [g,integral_const_mul]
  exact hs.sum_le_tsum _ (fun k _ => mul_nonneg (by positivity)
    (integral_nonneg fun t => mul_nonneg (pow_nonneg (h0 t) _) (sq_nonneg _)))

open NormalField ShearLift
open scoped InnerProductSpace

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {P U : Op D} {h M : ℝ}

/-- The exact moment law excludes the sharp CCR action even at exponent
one quarter. Only the launch adjoint is tested. -/
theorem tail_excludes_ccr (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hb : ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, 1-F t ≤ B * exp (-(t^2)/4))
    (hh : 0 < h) (x : D) (y : E) (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = ((∫ t : ℝ, F t ^ n * gauss t ^ 2 : ℝ) : ℂ)) :
    actAt h P U ≠ 1 := by
  intro ccr
  apply tail_series hF h0 h1 hb
  exact (moment_series hh x y ad u ccr _ (fun n =>
    integral_nonneg fun t => mul_nonneg (pow_nonneg (h0 t) n) (sq_nonneg _))
      (moment_antitone hF h0 h1) mom).1

theorem tail_excludes_normalized_ccr (hF : Continuous F) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hb : ∃ B > (0:ℝ), ∀ᶠ t : ℝ in atTop, 1-F t ≤ B * exp (-(t^2)/4))
    (hh : 0 < h) (x : D) (y : E) (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (a : ℝ) (hM : 0 < M)
    (mom : ∀ n : ℕ, ⟪j x,j (((normalize a M U)^n) x)⟫_ℂ =
      ((∫ t : ℝ, F t ^ n * gauss t ^ 2 : ℝ) : ℂ)) :
    actAt h P U ≠ 1 := by
  intro ccr
  exact tail_excludes_ccr hF h0 h1 hb (div_pos hh hM) x y ad (normalized_sym u a M)
    mom (normalized_ccr ccr a hM)

#print axioms tail_excludes_ccr
#print axioms tail_excludes_normalized_ccr
#print axioms critical_density
#print axioms tail_series

end ADM.Quantum.Sharp
