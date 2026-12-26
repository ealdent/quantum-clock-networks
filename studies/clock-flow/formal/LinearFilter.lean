import ClockFlow.Spectator

/-! The converse is a norm-decaying recurrence. It applies without
a cyclicity or multiplicity hypothesis on the original source. -/
noncomputable section
namespace ClockFlow.Calibration
open Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U X : E ≃ₗᵢ[ℂ] E} {e : E}

def frac (b : ℝ) : ℂ := (b:ℂ)/(b+2*I)
theorem small_frac (b : ℝ) : ‖frac b‖ < 1 := by
  have v : ‖(b:ℂ)‖ < ‖(b:ℂ)+2*I‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    simp only [Complex.sq_norm,Complex.normSq_apply]
    simp
  rw [frac,norm_div]
  exact (div_lt_one (lt_of_le_of_lt (norm_nonneg _) v)).mpr v

theorem expand (b x : ℝ) :
    phase (x+b) - frac b * (phase x * phase (x+b)) =
      frac b + (1-2*frac b)*phase x := by
  have j : (b:ℂ)+2*I ≠ 0 := by
    intro v
    have := congrArg Complex.im v
    norm_num at this
  have p := denom x
  have d := denom (x+b)
  rw [ofReal_add] at d
  unfold phase frac
  rw [ofReal_add]
  have j' : (b:ℂ)+I*2 ≠ 0 := by rw [mul_comm I]; exact j
  field_simp [j,j']
  ring

theorem compile {x : E} {c : ℂ} (g : ‖c‖ < 1) (a : Ahead U e (x-c • U x)) :
    Ahead U e x := by
  have bound (n : ℕ) (y : E) (h : ∀ k : ℕ, inner ℂ ((U^k) e) y = 0) :
      ‖inner ℂ x y‖ ≤ ‖c‖^n * (‖x‖*‖y‖) := by
    induction n generalizing y with
    | zero => rw [pow_zero,one_mul]; exact norm_inner_le_norm _ _
    | succ n ih =>
      have d := a y h
      rw [inner_sub_left,inner_smul_left,U.inner_map_eq_flip,sub_eq_zero] at d
      rw [d,norm_mul,show ‖(starRingEnd ℂ) c‖ = ‖c‖ from norm_conj c,
        pow_succ',mul_assoc,← U.symm.norm_map y]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply ih
      intro k
      rw [← U.inner_map_eq_flip,← succ_op]
      exact h _
  intro y h
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) g).mul_const (‖x‖*‖y‖)
  rw [zero_mul] at p
  exact norm_le_zero_iff.mp (ge_of_tendsto p (Filter.Eventually.of_forall (fun n => bound n y h)))

theorem forward_of_shift (b : ℝ)
    (h : X e - frac b • U (X e) = frac b • e + (1-2*frac b) • U e) :
    Ahead U e (X e) := by
  apply compile (small_frac b)
  rw [h]
  intro y j
  rw [inner_add_left,inner_smul_left,inner_smul_left,
    show inner ℂ e y = 0 from by simpa using j 0,
    show inner ℂ (U e) y = 0 from by simpa using j 1,mul_zero,mul_zero,add_zero]

end ClockFlow.Calibration
