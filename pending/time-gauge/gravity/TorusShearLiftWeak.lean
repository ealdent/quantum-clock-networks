import TorusShearLiftBuild
import Mathlib.Algebra.Polynomial.Derivative

/-! # Sharp position calculus and the common-domain weak test -/
noncomputable section
namespace ADM.Quantum.ShearLift
open TorusSpace Wheeler HJ NormalField
open NormalField.Erase (X base read_X X_at)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 1050000

variable {A B : Tensor R} {z : Q}

open scoped InnerProductSpace
variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {j : D →ₗ[ℂ] E} {K F P U V : Op D} {Q₀ : Tensor R → Op D}

private theorem sym_sum {T : I → Op D} (h : ∀ i, NormalField.Sym j (T i)) :
    NormalField.Sym j (∑ i, T i) := by
  rw [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem sym_push (k : NormalField.Sym j K) (u : NormalField.Sym j U)
    (v : NormalField.Sym j V) : NormalField.Sym j (move (rate K U) V) :=
  ((k.move u).scale _ (by simp [map_ofNat])).move v

private theorem sym_sub (u : NormalField.Sym j U) (v : NormalField.Sym j V) :
    NormalField.Sym j (U-V) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ V]
  exact u.add (v.scale _ (by simp))

theorem build_sym (k : NormalField.Sym j K) (f : NormalField.Sym j F)
    (q : ∀ A, NormalField.Sym j (Q₀ A)) (A : Tensor R) :
    NormalField.Sym j (build K F Q₀ A) := by
  have d (B : Tensor R) : NormalField.Sym j (densityOp K Q₀ B) :=
    sym_sum fun _ => sym_sum fun _ =>
      sym_sub (sym_push k (q _) (q _)) (sym_push k (q _) (q _))
  refine generate_sym k f ?_ (d A)
  rw [inverseOp]
  refine NormalField.Sym.scale ?_ _ (by simp [map_ofNat])
  exact sym_sum fun _ => sym_sum fun _ => sym_push k (d _) (sym_push k (d _) (q _))

theorem move_mul (P U V : Op D) :
    move P (U * V) = move P U * V + U * move P V := by
  simp only [move,smul_mul_assoc,mul_smul_comm,← smul_add,sub_mul,mul_sub,mul_assoc]
  apply congrArg (Complex.I • ·)
  abel

theorem mul_move (P U V : Op D) :
    move (P * U) V = P * move U V + move P V * U := by
  simp only [move,smul_mul_assoc,mul_smul_comm,← smul_add,sub_mul,mul_sub,mul_assoc]
  apply congrArg (Complex.I • ·)
  abel

theorem sym_product (u : NormalField.Sym j U) (v : NormalField.Sym j V) (h : move U V = 0) :
    NormalField.Sym j (U * V) := by
  have comm : U * V = V * U := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  intro x y
  rw [Module.End.mul_apply,u,v,← Module.End.mul_apply,← comm]

/-- This applies to a sharp position, including a position on a larger
domain whose vacuum distribution is prescribed by a POVM. -/
theorem polynomial_rate {k : Type*} [CommSemiring k] [Algebra k (Op D)]
    (h : move P U = 1) (p : Polynomial k) :
    move P (Polynomial.aeval U p) = Polynomial.aeval U (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C,Polynomial.derivative_C,map_zero,move,Algebra.commutes,sub_self,
      smul_zero]
  | add p q hp hq =>
    rw [map_add,map_add,map_add,move_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one,
      map_add,map_mul _ _ Polynomial.X,map_mul _ _ Polynomial.X,Polynomial.aeval_X,
      move_mul,h,ih,mul_one]

/-- The bound only needs an adjoint action of P on the one test vector.
The position effect U may be a compression. -/
theorem weak_bound (x : D) (y : E) (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ)
    (u : NormalField.Sym j U) :
    ‖⟪j x,j (move P U x)⟫_ℂ‖ ≤ (‖y‖ + ‖j (P x)‖) * ‖j (U x)‖ := by
  rw [move_apply,map_smul,map_sub,inner_smul_right,inner_sub_right,ad,← u x (P x),
    norm_mul,Complex.norm_I,one_mul]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans (le_of_eq (by ring)))

/-- The physical convention i/ℏ times the commutator. -/
def actAt (h : ℝ) (P U : Op D) := (h:ℂ)⁻¹ • move P U

theorem actAt_scaled {h : ℝ} (hh : h ≠ 0) (P U : Op D) :
    actAt h ((h:ℂ) • P) U = move P U := by
  rw [actAt,smul_move,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hh)]

theorem weak_hbar {h : ℝ} (hh : 0 < h) (x : D) (y : E)
    (ad : ∀ z, ⟪j x,j (P z)⟫_ℂ = ⟪y,j z⟫_ℂ) (u : NormalField.Sym j U) :
    ‖⟪j x,j (actAt h P U x)⟫_ℂ‖ ≤ (‖y‖ + ‖j (P x)‖) / h * ‖j (U x)‖ := by
  rw [actAt,LinearMap.smul_apply,map_smul,inner_smul_right,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left (weak_bound x y ad u) (inv_nonneg.mpr hh.le)).trans
    (le_of_eq (by ring))

#print axioms build_sym
#print axioms sym_product
#print axioms polynomial_rate
#print axioms weak_bound
#print axioms actAt_scaled
#print axioms weak_hbar

end ADM.Quantum.ShearLift
