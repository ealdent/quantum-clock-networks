import SplitGaussianPulseBase

/-! # Taylor estimate from a scalar derivative recurrence -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

variable {c : ℂ} {f : ℕ → ℝ → ℂ}

private def coef (c : ℂ) (k : ℕ) (r : ℝ) : ℂ :=
  (c * (1-(r:ℂ)))^k / (k.factorial:ℂ)

private theorem coef_derivative (c : ℂ) (k : ℕ) (r : ℝ) :
    HasDerivAt (coef c (k+1)) (-c * coef c k r) r := by
  have h₁ := ((((hasDerivAt_id' r).ofReal_comp.const_sub 1).const_mul c).pow (k+1)).div_const
    ((k+1).factorial:ℂ)
  refine h₁.congr_deriv ?_
  rw [coef,Nat.factorial_succ,Nat.cast_mul,Complex.ofReal_one,Nat.add_sub_cancel]
  have hk : ((k+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

private def jet (c : ℂ) (f : ℕ → ℝ → ℂ) (n : ℕ) (r : ℝ) : ℂ :=
  ∑ k ∈ range (n+1), coef c k r * f k r

private theorem jet_derivative
    (hd : ∀ k r, HasDerivAt (f k) (c * f (k+1) r) r) (n : ℕ) (r : ℝ) :
    HasDerivAt (jet c f n) (coef c n r * (c * f (n+1) r)) r := by
  induction n with
  | zero =>
    unfold jet
    simpa [coef] using hd 0 r
  | succ n ih =>
    have he : jet c f (n+1) = fun x => jet c f n x + coef c (n+1) x * f (n+1) x := by
      funext x
      rw [jet,jet,sum_range_succ]
    rw [he]
    refine (ih.add ((coef_derivative c n r).mul (hd (n+1) r))).congr_deriv ?_
    ring

private theorem integral_weight (n : ℕ) :
    (∫ r in (0:ℝ)..1, (1-r)^n) = 1 / ((n+1:ℕ):ℝ) := by
  have hd (r : ℝ) : HasDerivAt (fun x : ℝ => -((1-x)^(n+1)) / ((n+1:ℕ):ℝ))
      ((1-r)^n) r := by
    refine ((((hasDerivAt_id' r).const_sub 1).pow (n+1)).neg.div_const _).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (((continuous_const.sub continuous_id).pow n).intervalIntegrable _ _)]
  simp [neg_div]

/-- Only the highest scalar term needs a bound. No analyticity of cutoff
vectors and no estimate uniform in n are required. -/
theorem scalar_remainder (hd : ∀ k r, HasDerivAt (f k) (c * f (k+1) r) r)
    (n : ℕ) {C : ℝ} (hC : ∀ r, ‖f (n+1) r‖ ≤ C) :
    ‖f 0 1 - ∑ k ∈ range (n+1), c^k / (k.factorial:ℂ) * f k 0‖ ≤
      ‖c‖^(n+1) / ((n+1).factorial:ℝ) * C := by
  have he₁ : jet c f n 1 = f 0 1 := by
    rw [jet,sum_range_succ']
    simp [coef]
  have he₀ : jet c f n 0 = ∑ k ∈ range (n+1), c^k / (k.factorial:ℂ) * f k 0 := by
    simp [jet,coef]
  have hcont : Continuous (fun r => coef c n r * (c * f (n+1) r)) := by
    have hf : Continuous (f (n+1)) := continuous_iff_continuousAt.mpr fun r =>
      (hd (n+1) r).continuousAt
    unfold coef
    fun_prop
  rw [←he₁,←he₀,←intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => jet_derivative hd n x) (hcont.intervalIntegrable _ _)]
  let d := ‖c‖^(n+1) / (n.factorial:ℝ) * C
  have hi : (∫ r in (0:ℝ)..1, d * (1-r)^n) = ‖c‖^(n+1) / ((n+1).factorial:ℝ) * C := by
    rw [intervalIntegral.integral_const_mul, integral_weight, Nat.factorial_succ,Nat.cast_mul]
    unfold d
    rw [div_mul_eq_div_div]
    ring
  rw [←hi]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Eventually.of_forall fun r hr => ?_)
    ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).intervalIntegrable _ _)
  rw [norm_mul,norm_mul]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hC r) (norm_nonneg _)) (norm_nonneg _)).trans_eq
  rw [coef,norm_div,norm_pow,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.2),Complex.norm_natCast,mul_pow]
  unfold d
  ring

#print axioms scalar_remainder
end ADM.SplitWick.Recovery
