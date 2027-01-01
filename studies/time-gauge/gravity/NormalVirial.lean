import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weak virial estimate for a canonical matter mode of an indefinite normal generator -/
noncomputable section
namespace ADM.Quantum.NormalField
open Filter
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 180000

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The domain need have neither a Hilbert completion nor a faithful realisation. -/
def Sym (J : D →ₗ[ℂ] E) (A : Module.End ℂ D) : Prop :=
  ∀ x y, ⟪J (A x),J y⟫_ℂ = ⟪J x,J (A y)⟫_ℂ

/-- The three commutator equations hold on one test, modulo the representation kernel.
The force may include interactions, geometric fluctuations and contact terms. -/
structure Mode (J : D →ₗ[ℂ] E) (H Q P : Module.End ℂ D) (x : D) (F : E) : Prop where
  unit : ‖J x‖ = 1
  normal : Sym J H
  field : Sym J Q
  momentum : Sym J P
  canonical : J (Q (P x)) = J (P (Q x)) + Complex.I • J x
  velocity : J (H (Q x)) = J (Q (H x)) - Complex.I • J (P x)
  force : J (H (P x)) = J (P (H x)) + Complex.I • F

variable {J : D →ₗ[ℂ] E} {H Q P : Module.End ℂ D} {x : D} {F : E}

namespace Mode
variable (m : Mode J H Q P x F)
include m

theorem uncertainty : 1 ≤ 2 * ‖J (Q x)‖ * ‖J (P x)‖ := by
  have a : ⟪J (Q x),J (P x)⟫_ℂ - ⟪J (P x),J (Q x)⟫_ℂ = Complex.I := by
    rw [m.field x (P x),m.momentum x (Q x),m.canonical,inner_add_right,
      inner_smul_right,inner_self_eq_norm_sq_to_K,m.unit]
    simp
  calc
    1 = ‖⟪J (Q x),J (P x)⟫_ℂ - ⟪J (P x),J (Q x)⟫_ℂ‖ := by rw [a,Complex.norm_I]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _)).trans (le_of_eq (by ring)))

/-- Pair [H,Q] with P and move H, P and Q through the inner product once. -/
theorem identity :
    ⟪J (P x),J (P x)⟫_ℂ =
      ⟪F,J (Q x)⟫_ℂ + ⟪J (H x),J x⟫_ℂ +
        Complex.I * (⟪J (Q (H x)),J (P x)⟫_ℂ - ⟪J (P x),J (Q (H x))⟫_ℂ) := by
  have e := m.normal (P x) (Q x)
  have c : J (P (Q x)) = J (Q (P x)) - Complex.I • J x := by
    rw [m.canonical,add_sub_cancel_right]
  rw [m.force,m.velocity,inner_add_left,inner_smul_left,Complex.conj_I,
    m.momentum (H x) (Q x),c,inner_sub_right,inner_smul_right,← m.field (H x) (P x),
    inner_sub_right,inner_smul_right] at e
  have a := congrArg (fun z : ℂ => Complex.I*z) e
  simp only [mul_add,mul_sub,← mul_assoc,Complex.I_mul_I,mul_neg] at a
  linear_combination -a

theorem estimate :
    ‖J (P x)‖^2 ≤ ‖J (Q x)‖ * ‖F‖ + ‖J (H x)‖ +
      2 * ‖J (P x)‖ * ‖J (Q (H x))‖ := by
  have a := congrArg norm m.identity
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at a
  rw [a]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_comm]
      exact norm_inner_le_norm _ _
    · simpa only [m.unit,mul_one] using norm_inner_le_norm (J (H x)) (J x)
  · rw [norm_mul,Complex.norm_I,one_mul]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
      (norm_inner_le_norm _ _)).trans (le_of_eq (by ring)))

end Mode

#print axioms Mode.uncertainty
#print axioms Mode.identity
#print axioms Mode.estimate
end ADM.Quantum.NormalField
