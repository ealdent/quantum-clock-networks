import ClockFlow.MomentPeak

/-! Each additional peak factor costs a fixed multiplier less than one
under the hypothesized exponential moment bound. -/
noncomputable section
namespace ClockFlow.Support
open MeasureTheory
variable {r p A : ℝ} {f : ℝ → ℝ}

def Moments (f : ℝ → ℝ) (A r : ℝ) :=
  ∀ n : ℕ, |∫ x in (0:ℝ)..1, x^n*f x| ≤ A*r^n

def weighted (f : ℝ → ℝ) (p : ℝ) (n k j : ℕ) :=
  ∫ x in (0:ℝ)..1, (x/p)^j * peak n (x/p)^k * f x

theorem Moments.scale (h : Moments f A r) (c : ℝ) :
    Moments (fun x => c*f x) (|c| * A) r := by
  intro k
  have t (x : ℝ) : x^k*(c*f x)=c*(x^k*f x) := by ring
  simp_rw [t]
  rw [intervalIntegral.integral_const_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

theorem step (c : Continuous f) (p : ℝ) (n k j : ℕ) :
    weighted f p n (k+1) j =
      (1+n:ℝ)*weighted f p n k (j+n) - n*weighted f p n k (j+n+1) := by
  have u (i : ℕ) : Continuous fun x => (x/p)^i * peak n (x/p)^k * f x := by
    unfold peak
    fun_prop
  unfold weighted
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((continuous_const.mul (u _)).intervalIntegrable 0 1)
      ((continuous_const.mul (u _)).intervalIntegrable 0 1)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  simp only [pow_succ (peak _ _),pow_add,pow_one]
  unfold peak
  ring

theorem Moments.peaks (h : Moments f A r) (hf : Continuous f) (hr : 0 < r)
    (pr : r < p) (n k j : ℕ) :
    |weighted f p n k j| ≤ A*(r/p)^j * price n (r/p)^k := by
  have hp := hr.trans pr
  have l : r/p < 1 := (div_lt_one hp).mpr pr
  have a : 0 ≤ A := by simpa using (abs_nonneg _).trans (h 0)
  induction k generalizing j with
  | zero =>
    have q (x : ℝ) : (x/p)^j*f x = (p^j)⁻¹ * (x^j*f x) := by rw [div_pow]; ring
    simp only [weighted,pow_zero,mul_one,q]
    rw [intervalIntegral.integral_const_mul,abs_mul,abs_of_pos (by positivity : 0 < (p^j)⁻¹),
       div_pow,div_eq_mul_inv,← mul_assoc,mul_comm ((p^j)⁻¹)]
    exact mul_le_mul_of_nonneg_right (h j) (by positivity)
  | succ k ih =>
    rw [step hf]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+(n:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih (j+n)) (by positivity))
      (mul_le_mul_of_nonneg_left (ih (j+n+1)) (by positivity))).trans
    have b : 0 ≤ price n (r/p) := by unfold price; positivity
    have t := mul_le_of_le_one_right (show 0 ≤ A*(r/p)^(j+n)*price n (r/p)^k by positivity)
      l.le
    rw [pow_succ (r/p) (j+n),pow_succ (price n (r/p))]
    nth_rw 4 [price]
    rw [pow_add] at t ⊢
    linarith [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end ClockFlow.Support
