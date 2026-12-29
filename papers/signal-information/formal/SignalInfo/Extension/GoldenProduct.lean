import SignalInfo.Extension.GoldenPowers

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology
open SignalInfo Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {E : Type} [Fintype E] [DecidableEq E]

section Product
variable {𝒜 : Type} [NormedRing 𝒜] [NormOneClass 𝒜]

/-- A telescoping estimate for powers in a possibly noncommutative algebra. -/
theorem powerError (X Y : 𝒜) {R : ℝ} (o : 1 ≤ R) (a : ‖X‖ ≤ R) (b : ‖Y‖ ≤ R)
    (m : ℕ) : ‖X^m - Y^m‖ ≤ R^m * ((m:ℝ) * ‖X-Y‖) := by
  have h : 0 ≤ R := zero_le_one.trans o
  induction m with
  | zero => simp
  | succ m ih =>
    have e : X^(m+1) - Y^(m+1) = (X^m-Y^m)*X + Y^m*(X-Y) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub,sub_add_sub_cancel]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul ih a (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_pow_le _ _).trans
        (pow_le_pow_left₀ (norm_nonneg _) b _)) (norm_nonneg _))) |>.trans ?_)
    rw [pow_succ,Nat.cast_succ]
    linarith only [mul_le_mul_of_nonneg_right o (show 0 ≤ R^m * ‖X-Y‖ by positivity)]

variable [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

theorem expMajorant (X : 𝒜) : ‖exp ℝ X‖ ≤ Real.exp ‖X‖ := by
  rw [Real.exp_eq_exp_ℝ]
  apply (expSeries_hasSum_exp (𝕂 := ℝ) X).norm_le_of_bounded (expSeries_hasSum_exp (𝕂 := ℝ) ‖X‖)
  intro k
  rw [expSeries_apply_eq,expSeries_apply_eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X k) (by positivity)

omit [NormOneClass 𝒜] in
theorem expStep (X : 𝒜) {m : ℕ} (h : m ≠ 0) :
    exp ℝ ((m:ℝ)⁻¹ • X) ^ m = exp ℝ X := by
  rw [← NormedSpace.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_inv_cancel₀ (by exact_mod_cast h),one_smul]

omit [NormOneClass 𝒜] in
theorem expFirstOrder (X Y : 𝒜) :
    Tendsto (fun m : ℕ => (m:ℝ) • (exp ℝ ((m:ℝ)⁻¹ • X) * exp ℝ ((m:ℝ)⁻¹ • Y) -
      exp ℝ ((m:ℝ)⁻¹ • (X+Y)))) atTop (𝓝 0) := by
  have d (B : 𝒜) : HasDerivAt (fun t : ℝ => exp ℝ (t • B)) B 0 := by
    simpa using hasDerivAt_exp_smul_const B (0:ℝ)
  have v := (((d X).mul (d Y)).sub (d (X+Y))).tendsto_slope_zero_right
  have u : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using v.comp u

/-- The Lie product formula, proved from the derivative at zero. -/
theorem productLimit (X Y : 𝒜) :
    Tendsto (fun m : ℕ => (exp ℝ ((m:ℝ)⁻¹ • X) * exp ℝ ((m:ℝ)⁻¹ • Y)) ^ m)
      atTop (𝓝 (exp ℝ (X+Y))) := by
  have v := (expFirstOrder X Y).norm.const_mul (Real.exp (‖X‖+‖Y‖))
  rw [norm_zero,mul_zero] at v
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ v
  filter_upwards [eventually_gt_atTop 0] with m h
  let t := (m:ℝ)⁻¹
  have k : 0 ≤ t := by unfold t; positivity
  let R := Real.exp (t * (‖X‖+‖Y‖))
  have a : 1 ≤ R := Real.one_le_exp (by positivity)
  have f (A : 𝒜) : ‖exp ℝ (t • A)‖ ≤ Real.exp (t * ‖A‖) := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg k] using expMajorant (t • A)
  have b : ‖exp ℝ (t • X) * exp ℝ (t • Y)‖ ≤ R := by
    unfold R
    rw [mul_add,Real.exp_add]
    exact (norm_mul_le _ _).trans (mul_le_mul (f X) (f Y) (norm_nonneg _) (Real.exp_pos _).le)
  have c : ‖exp ℝ (t • (X+Y))‖ ≤ R :=
    (f _).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_add_le _ _) k))
  have u := powerError _ _ a b c m
  have l : R^m = Real.exp (‖X‖+‖Y‖) := by
    rw [show R = Real.exp _ from rfl,← Real.exp_nat_mul,← mul_assoc,
      show (m:ℝ)*t = 1 from mul_inv_cancel₀ (by positivity),one_mul]
  rw [l,expStep _ h.ne'] at u
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  exact u

end Product

end SignalRead.Extension
