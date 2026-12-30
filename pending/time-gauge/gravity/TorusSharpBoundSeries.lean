import TorusSharpBound

/-! # The endpoint bound from finite geometric polynomials -/
noncomputable section
namespace ADM.Quantum.Sharp
open NormalField ShearLift
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 220000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {P U : Op D} {h M : ℝ}

private def geom (U : Op D) (N : ℕ) : Op D :=
  ∑ n ∈ Finset.range N, U^(n+1)

private theorem geom_succ (U : Op D) (N : ℕ) : geom U (N+1) = geom U N + U^(N+1) :=
  Finset.sum_range_succ _ _

private theorem geom_sym (u : NormalField.Sym j U) (N : ℕ) : NormalField.Sym j (geom U N) := by
  induction N with
  | zero => intro x y; simp [geom]
  | succ N ih =>
    rw [geom_succ]
    exact ih.add (sym_power u _)

private theorem geom_test (x : D) (ccr : actAt h P U = 1) (m : ℕ → ℝ)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) (N : ℕ) :
    ⟪j x,j (actAt h P (geom U N) x)⟫_ℂ =
      ((∑ n ∈ Finset.range N, ((n:ℝ)+1) * m n : ℝ) : ℂ) := by
  have he (A B : Op D) : actAt h P (A+B) = actAt h P A + actAt h P B := by
    rw [actAt,move_add,smul_add]
    rfl
  induction N with
  | zero => simp [geom,actAt,move_zero]
  | succ N ih =>
    rw [geom_succ,he,LinearMap.add_apply,map_add,inner_add_right,ih,
      action_succ ccr,LinearMap.smul_apply,map_smul,inner_smul_right,mom,
      Finset.sum_range_succ,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast]

private theorem geom_cross (x : D) (u : NormalField.Sym j U) (m : ℕ → ℝ)
    (ha : Antitone m) (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) (N : ℕ) :
    (⟪j (geom U N x),j ((U^(N+1)) x)⟫_ℂ).re ≤ (N:ℝ) * m N := by
  rw [geom,LinearMap.sum_apply,map_sum,sum_inner,Complex.re_sum]
  calc
    _ ≤ ∑ _n ∈ Finset.range N, m N := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [sym_power u,← Module.End.mul_apply,← pow_add,mom,Complex.ofReal_re]
      exact ha (by omega)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

private theorem geom_norm (x : D) (u : NormalField.Sym j U)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) (N : ℕ) :
    ‖j (geom U N x)‖^2 ≤ 2 * ∑ n ∈ Finset.range N, ((n:ℝ)+1) * m n := by
  induction N with
  | zero => simp [geom]
  | succ N ih =>
    rw [geom_succ,LinearMap.add_apply,map_add,norm_add_sq (𝕜:=ℂ),RCLike.re_to_complex,
      power_norm x u m mom,Finset.sum_range_succ]
    linarith only [ih,geom_cross x u m ha mom N,hm N,ha (show N ≤ 2*(N+1) by omega)]

/-- Each test is a finite polynomial. The bound is uniform in its length. -/
theorem moment_partial (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) (N : ℕ) :
    (∑ n ∈ Finset.range N, ((n:ℝ)+1) * m n) ≤ 2 * ((‖y‖ + ‖j (P x)‖) / h)^2 := by
  let S := ∑ n ∈ Finset.range N, ((n:ℝ)+1) * m n
  have hs : 0 ≤ S := Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (hm n)
  rcases hs.eq_or_lt with h₀|hp
  · exact h₀.ge.trans (by positivity)
  have he := weak_hbar hh x y ad (geom_sym u N)
  rw [geom_test x ccr m mom,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs] at he
  have hb := pow_le_pow_left₀ hs he 2
  rw [mul_pow] at hb
  apply le_of_mul_le_mul_right _ hp
  rw [← sq,mul_right_comm, mul_assoc]
  exact hb.trans ((mul_le_mul_of_nonneg_left (geom_norm x u m hm ha mom N) (sq_nonneg _)).trans_eq
    (by ring))

/-- In particular exact inverse-square tails are ruled out as well. -/
theorem moment_series (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) :
    Summable (fun n : ℕ => ((n:ℝ)+1) * m n) ∧
      (∑' n : ℕ, ((n:ℝ)+1) * m n) ≤ 2 * ((‖y‖ + ‖j (P x)‖) / h)^2 := by
  have h₀ (n : ℕ) : 0 ≤ ((n:ℝ)+1) * m n := mul_nonneg (by positivity) (hm n)
  have he := moment_partial hh x y ad u ccr m hm ha mom
  exact ⟨summable_of_sum_range_le h₀ he,Real.tsum_le_of_sum_range_le h₀ he⟩

theorem normalized_series (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1) (a : ℝ) (hM : 0 < M)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j (((normalize a M U)^n) x)⟫_ℂ = (m n : ℂ)) :
    Summable (fun n : ℕ => ((n:ℝ)+1) * m n) ∧
      (∑' n : ℕ, ((n:ℝ)+1) * m n) ≤ 2 * ((‖y‖ + ‖j (P x)‖) / (h/M))^2 :=
  moment_series (div_pos hh hM) x y ad (normalized_sym u a M)
    (normalized_ccr ccr a hM) m hm ha mom

#print axioms moment_partial
#print axioms moment_series
#print axioms normalized_series

end ADM.Quantum.Sharp
