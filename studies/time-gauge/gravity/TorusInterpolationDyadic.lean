import TorusInterpolation

/-! # A first-order remainder from dyadic second differences -/
noncomputable section
namespace ADM.Quantum.TorusInterpolation
open TorusSpace TorusSpace.KernelTrace

variable {ι : Type}

open Filter
open scoped Topology

private theorem quarter_step : (1/2 : ℝ) ^ (1/4 : ℝ) ≤ 9/10 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2)]
  norm_num

/-- Only the derivative at zero is used. The second-difference control
can in fact be restricted to positive dyadic arguments. -/
theorem second_bound (f : ℝ → ℝ) (l B : ℝ) (h : HasDerivAt f l 0) (hb : 0 ≤ B)
    (he : ∀ t : ℝ, 0 < t → t ≤ 1 → |f t - 2 * f (t/2) + f 0| ≤ B * t ^ (5/4 : ℝ)) :
    |f 1 - f 0 - l| ≤ 10 * B := by
  let t (n : ℕ) := (1/2 : ℝ)^n
  let q (n : ℕ) := (f (t n) - f 0) / t n
  have hp (n : ℕ) : 0 < t n := pow_pos (by norm_num) _
  have hd (n : ℕ) : t (n+1) = t n / 2 := by unfold t; rw [pow_succ]; ring
  have h₁ (n : ℕ) : |q n - q (n+1)| ≤ B * (t n ^ (1/4:ℝ)) := by
    have hz := (hp n).ne'
    have e : q n - q (n+1) = (f (t n) - 2 * f (t n/2) + f 0) / t n := by
      unfold q
      rw [hd]
      field_simp
      ring
    rw [e,abs_div,abs_of_pos (hp n),div_le_iff₀ (hp n)]
    have g := he (t n) (hp n) (pow_le_one₀ (by norm_num) (by norm_num))
    rw [show (5/4:ℝ) = 1/4+1 by norm_num,Real.rpow_add (hp n),Real.rpow_one,← mul_assoc] at g
    exact g
  have h₂ (n : ℕ) : |f 1 - f 0 - q n| ≤ 10 * B * (1 - t n ^ (1/4:ℝ)) := by
    induction n with
    | zero => simp [q,t]
    | succ n ih =>
      apply (abs_sub_le _ (q n) _).trans
      refine (add_le_add ih (h₁ n)).trans ?_
      rw [show t (n+1) = t n * (1/2) from pow_succ _ _,
        Real.mul_rpow (hp n).le (by norm_num : (0:ℝ) ≤ 1/2)]
      have ht := mul_le_mul_of_nonneg_left quarter_step
        (mul_nonneg hb (Real.rpow_nonneg (hp n).le (1/4:ℝ)))
      linarith only [ht]
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall hp⟩
  have hq : Tendsto q atTop (𝓝 l) := by
    simpa only [q,Function.comp_def,zero_add,smul_eq_mul,div_eq_inv_mul]
      using h.tendsto_slope_zero_right.comp ht
  refine le_of_tendsto (tendsto_const_nhds.sub hq).abs (Eventually.of_forall fun n =>
    (h₂ n).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.rpow_nonneg (hp n).le _))

#print axioms second_bound

end ADM.Quantum.TorusInterpolation
