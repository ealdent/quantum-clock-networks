import SplitGaussianPulseBase

/-! # Gaussian moment series and factorial tail control -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

open ADM.Split.IID

theorem odd_gaussian (z : ℂ) (n : ℕ) : gaussian z (2*n+1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega,gaussian,ih,mul_zero]

theorem even_weight (c z : ℂ) (n : ℕ) :
    c^(2*n) / ((2*n).factorial:ℂ) * gaussian z (2*n) =
      (c^2 * z / 2)^n / (n.factorial:ℂ) := by
  induction n with
  | zero => simp [gaussian]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,gaussian,pow_add,Nat.factorial_succ (2*n+1),
      Nat.factorial_succ (2*n),Nat.factorial_succ n,pow_succ]
    push_cast
    calc
      _ = (c^(2*n) / ((2*n).factorial:ℂ) * gaussian z (2*n)) *
            (c^2 * z / 2) / ((n:ℂ)+1) := by
        have h₁ : (2:ℂ)*n+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*n)
        have h₂ : (2:ℂ)*n+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*n+1)
        have h₃ : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp
        ring
      _ = _ := by rw [ih, div_mul_eq_div_div]; ring

theorem series_gaussian (c z b : ℂ) (n : ℕ) :
    (∑ k ∈ range (2*n+1), c^k / (k.factorial:ℂ) * (gaussian z k * b)) =
      (∑ k ∈ range (n+1), (c^2*z/2)^k / (k.factorial:ℂ)) * b := by
  induction n with
  | zero => simp [gaussian]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega, sum_range_succ, sum_range_succ,ih,
      odd_gaussian,zero_mul,mul_zero,add_zero,show 2*n+1+1 = 2*(n+1) by omega,
      ←mul_assoc (c^_ / _),even_weight,sum_range_succ _ (n+1),add_mul]

theorem tendsto_gaussian (V t : ℝ) (b : ℂ) :
    Tendsto (fun n => ∑ k ∈ range (2*n+1), (-Complex.I*(t:ℂ))^k / (k.factorial:ℂ) *
        (gaussian (V:ℂ) k * b)) atTop (𝓝 ((Real.exp (-V*t^2/2):ℂ) * b)) := by
  have he : (-Complex.I * (t:ℂ))^2 * (V:ℂ) / 2 = ((-V*t^2/2:ℝ):ℂ) := by
    rw [mul_pow,neg_sq,Complex.I_sq]
    push_cast
    ring
  simp only [series_gaussian,he,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  exact (((NormedSpace.expSeries_div_hasSum_exp ℂ ((-V*t^2/2:ℝ):ℂ)).tendsto_sum_nat).comp
    (tendsto_add_atTop_nat 1)).mul_const _

theorem even_gaussian_bound (z : ℂ) (n : ℕ) :
    ‖gaussian z (2*n)‖ ≤ (2*‖z‖)^n * (n.factorial:ℝ) := by
  induction n with
  | zero => simp [gaussian]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,gaussian,norm_mul,norm_mul,
      ←Nat.cast_add_one,Complex.norm_natCast,Nat.factorial_succ,pow_succ]
    push_cast
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (show (2:ℝ)*n+1 ≤ 2*(n+1) by linarith)
      (norm_nonneg _)) ih (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

#print axioms odd_gaussian
#print axioms even_weight
#print axioms series_gaussian
#print axioms tendsto_gaussian
#print axioms even_gaussian_bound
end ADM.SplitWick.Recovery
