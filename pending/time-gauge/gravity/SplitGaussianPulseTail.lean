import SplitGaussianPulseSeries

/-! # An even moment bounds the limiting Taylor error -/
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

private theorem tail_compare (c z : ℂ) (P : ℝ) (n : ℕ) :
    (‖c‖^n / (n.factorial:ℝ) * (Real.sqrt ‖gaussian z (2*n)‖ * P))^2 ≤
    (‖c‖^2 * (2*‖z‖))^n / (n.factorial:ℝ) * P^2 := by
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (norm_nonneg _)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (even_gaussian_bound z n) (sq_nonneg P)) (by positivity)).trans_eq ?_
  rw [mul_pow (‖c‖^2),←pow_mul,←pow_mul, Nat.mul_comm n 2]
  field_simp

theorem tail_limit (c z : ℂ) {P : ℝ} (hP : 0 ≤ P) :
    Tendsto (fun n => ‖c‖^n / (n.factorial:ℝ) * (Real.sqrt ‖gaussian z (2*n)‖ * P))
      atTop (𝓝 0) := by
  have hs := ((NormedSpace.expSeries_div_hasSum_exp ℝ
    (‖c‖^2 * (2*‖z‖))).summable.tendsto_atTop_zero).mul_const (P^2)
  rw [zero_mul] at hs
  have hh := squeeze_zero (fun n => sq_nonneg _) (tail_compare c z P) hs
  have hn (n : ℕ) : 0 ≤ ‖c‖^n / (n.factorial:ℝ) *
      (Real.sqrt ‖gaussian z (2*n)‖ * P) := by positivity
  simpa only [Real.sqrt_sq (hn _),Real.sqrt_zero] using hh.sqrt

theorem symmetric_power (ha : Energy.Symmetric A) (k : ℕ) :
    Energy.Symmetric (fun j => A j ^ k) := by
  induction k with
  | zero => intro j u v; simp
  | succ k ih =>
    intro j u v
    dsimp only
    rw [pow_succ',Module.End.mul_apply,ha j,ih j]
    dsimp only
    rw [←Module.End.mul_apply,←pow_succ,←pow_succ']

/-- Every fixed power has a norm limit, even in an arbitrary realization. -/
theorem GaussianMoments.power_norm (h : GaussianMoments A V)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (k : ℕ) (u : Poly β κ) :
    Tendsto (fun j => ‖J (((A j)^k) u)‖) atTop
      (𝓝 (Real.sqrt ‖gaussian (V:ℂ) (2*k)‖ * ‖J u‖)) := by
  have he (w : Poly β κ) : ‖gram w w‖ = ‖J w‖^2 := by
    rw [←hJ.inner,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _)]
  have hm := (h (2*k) u u).norm
  rw [norm_mul,he] at hm
  have hh : Tendsto (fun j => ‖J (((A j)^k) u)‖^2) atTop
      (𝓝 (‖gaussian (V:ℂ) (2*k)‖ * ‖J u‖^2)) := by
    refine hm.congr' ?_
    filter_upwards with j
    rw [two_mul,pow_add,Module.End.mul_apply,←symmetric_power ha k j,he]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (norm_nonneg _)] using hh.sqrt

#print axioms tail_limit
#print axioms symmetric_power
#print axioms GaussianMoments.power_norm
end ADM.SplitWick.Recovery
