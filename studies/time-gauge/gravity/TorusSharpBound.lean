import TorusSharpBoundCore

/-! # Affine normalization of a sharp position on the original domain -/
noncomputable section
namespace ADM.Quantum.Sharp
open NormalField ShearLift
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 220000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {P U : Op D} {h M : ℝ}

/-- Affine map used to place an interval of position readings inside [0,1]. -/
def normalize (a M : ℝ) (U : Op D) : Op D :=
  (M:ℂ)⁻¹ • (U + (a:ℂ) • (1 : Op D))

theorem normalized_sym (u : NormalField.Sym j U) (a M : ℝ) :
    NormalField.Sym j (normalize a M U) := by
  have hi : NormalField.Sym j (1 : Op D) := fun _ _ => rfl
  exact (u.add (hi.scale (a:ℂ) (by simp))).scale _ (by simp)

theorem normalized_ccr (ccr : actAt h P U = 1) (a : ℝ) (hM : 0 < M) :
    actAt (h/M) P (normalize a M U) = 1 := by
  have h₀ : move P 1 = 0 := by simp [move]
  have h₁ : ((h/M:ℝ) : ℂ)⁻¹ * (M:ℂ)⁻¹ = (h:ℂ)⁻¹ := by
    rw [Complex.ofReal_div,inv_div,div_eq_mul_inv,mul_right_comm,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hM.ne'),one_mul]
  rw [actAt,normalize,move_smul,move_add,move_smul,h₀,smul_zero,add_zero,smul_smul,h₁]
  exact ccr

/-- No hypothesis on the adjoint of a rescaled momentum is needed. The
original common domain and original adjoint vector suffice. -/
theorem normalized_bound_explicit (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1) (a : ℝ) (hM : 0 < M)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j (((normalize a M U)^n) x)⟫_ℂ = (m n : ℂ)) (n : ℕ) :
    ((n:ℝ)+1)^2 * m n ≤ ((‖y‖ + ‖j (P x)‖) / (h/M))^2 :=
  moment_bound_explicit (div_pos hh hM) x y ad (normalized_sym u a M)
    (normalized_ccr ccr a hM) m hm ha mom n

theorem normalized_bound (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) (ccr : actAt h P U = 1) (a : ℝ) (hM : 0 < M)
    (m : ℕ → ℝ) (hm : ∀ n, 0 ≤ m n) (ha : Antitone m)
    (mom : ∀ n : ℕ, ⟪j x,j (((normalize a M U)^n) x)⟫_ℂ = (m n : ℂ)) :
    ∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^2 * m n ≤ C :=
  ⟨_,normalized_bound_explicit hh x y ad u ccr a hM m hm ha mom⟩

#print axioms normalized_sym
#print axioms normalized_ccr
#print axioms normalized_bound_explicit
#print axioms normalized_bound

end ADM.Quantum.Sharp
