import TorusShearLiftWeak

/-! # A sharp canonical commutator bounds all decreasing position moments -/
noncomputable section
namespace ADM.Quantum.Sharp
open NormalField ShearLift
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 220000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {P U : Op D} {h M : ℝ}

theorem sym_power (u : NormalField.Sym j U) (n : ℕ) : NormalField.Sym j (U ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun _ _ => rfl
  | succ n ih =>
    rw [pow_succ]
    apply sym_product ih u
    rw [move,← pow_succ,← pow_succ',sub_self,smul_zero]

theorem action_succ (ccr : actAt h P U = 1) (n : ℕ) :
    actAt h P (U ^ (n+1)) = ((n:ℂ) + 1) • (U ^ n) := by
  induction n with
  | zero => simpa using ccr
  | succ n ih =>
    have hl : actAt h P (U^(n+1)*U) =
        actAt h P (U^(n+1))*U + U^(n+1)*actAt h P U := by
      simp only [actAt,move_mul,smul_add,mul_smul_comm,smul_mul_assoc]
    rw [pow_succ _ (n+1),hl,ih,ccr,smul_mul_assoc,← pow_succ,mul_one,Nat.cast_succ,
      add_smul ((n:ℂ)+1) 1,one_smul]

theorem power_norm (x : D) (u : NormalField.Sym j U) (m : ℕ → ℝ)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) (n : ℕ) :
    ‖j ((U^n) x)‖^2 = m (2*n) := by
  have he := sym_power u n x ((U^n) x)
  rw [← Module.End.mul_apply,← pow_add,← two_mul,mom,inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he

/-- The exact indices in the Schwarz bound on adjacent powers. No positivity
or monotonicity of the odd moments is needed for this step. -/
theorem moment_step (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1)
    (m : ℕ → ℝ) (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) (n : ℕ) :
    ((n:ℝ)+1)^2 * (m n)^2 ≤ ((‖y‖ + ‖j (P x)‖) / h)^2 * m (2*(n+1)) := by
  have hb := weak_hbar hh x y ad (sym_power u (n+1))
  rw [action_succ ccr,LinearMap.smul_apply,map_smul,inner_smul_right,mom,norm_mul,
    ← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at hb
  have he := pow_le_pow_left₀ (by positivity) hb 2
  rwa [mul_pow,sq_abs,sq_abs,mul_pow,power_norm x u m mom] at he

/-- Only a single adjoint vector at the launch and symmetry of the sharp
position on a common invariant domain are used. -/
theorem moment_bound_explicit (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) (n : ℕ) :
    ((n:ℝ)+1)^2 * m n ≤ ((‖y‖ + ‖j (P x)‖) / h)^2 := by
  rcases (hm n).eq_or_lt with he|hp
  · rw [← he,mul_zero]
    exact sq_nonneg _
  apply le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← sq]
  exact (moment_step hh x y ad u ccr m mom n).trans
    (mul_le_mul_of_nonneg_left (ha (show n ≤ 2*(n+1) by omega)) (sq_nonneg _))

theorem moment_bound (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j ((U^n) x)⟫_ℂ = (m n : ℂ)) :
    ∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^2 * m n ≤ C :=
  ⟨_,moment_bound_explicit hh x y ad u ccr m hm ha mom⟩

#print axioms sym_power
#print axioms action_succ
#print axioms power_norm
#print axioms moment_step
#print axioms moment_bound_explicit
#print axioms moment_bound

end ADM.Quantum.Sharp
