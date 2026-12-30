import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Op (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →ₗ[ℂ] H

structure Bit (R : Op H) : Prop where
  inv : ∀ x, R (R x) = x
  sym : ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ

variable {A B : Op H}

theorem Bit.neg (h : Bit A) : Bit (-A) where
  inv x := by simp [h.inv]
  sym x y := by simp [inner_neg_left,inner_neg_right,h.sym]

def yes (A : Op H) : Op H := (1/2:ℂ) • (LinearMap.id + A)

theorem yes_apply (R : Op H) (x : H) : yes R x = (1/2:ℂ) • (x+R x) := by
  simp [yes]

theorem split (A : Op H) (x : H) : yes A x + yes (-A) x = x := by
  simp only [yes_apply,LinearMap.neg_apply]
  module

theorem Bit.proj (a : Bit A) (x : H) : yes A (yes A x) = yes A x := by
  simp only [yes_apply,map_add,map_smul,a.inv]
  module

theorem Bit.flip (a : Bit A) (x y : H) :
    ⟪yes A x,y⟫_ℂ = ⟪x,yes A y⟫_ℂ := by
  simp only [yes_apply,inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    a.sym,map_div₀,map_one,map_ofNat]

theorem Bit.square (a : Bit A) (x : H) : ⟪x,yes A x⟫_ℂ = (‖yes A x‖^2:ℝ) := by
  have y := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (yes A x)
  rw [a.flip,a.proj,RCLike.ofReal_eq_complex_ofReal] at y
  simpa only [Complex.ofReal_pow] using y

def weight (c : ℝ) := (1+c)/2

def defect (A B : Op H) (c : ℝ) : Op H :=
  A.comp B + B.comp A - ((2:ℂ)*c) • LinearMap.id

theorem vector (A B : Op H) (c : ℝ) (x : H) :
    defect A B c x = A (B x) + B (A x) - ((2:ℂ)*c) • x := by simp [defect]

/-- The last three readings are A,B,A. This gives a vector residual even if
the incoming vector was obtained on a zero probability branch. -/
theorem compressed (a : Bit A) (B : Op H) (c : ℝ) (x : H) :
    yes A (yes B (yes A x)) - (weight c:ℂ) • yes A x =
             (1/4:ℂ) • yes A (defect A B c x) := by
  simp only [yes_apply,vector,weight,map_add,map_sub,map_smul,a.inv]
  push_cast
  module

theorem opposite (A B : Op H) (c : ℝ) (x : H) :
    defect (-A) B (-c) x = -defect A B c x := by
  simp only [vector,LinearMap.neg_apply,map_neg,Complex.ofReal_neg]
  module

end ModularTime.Clifford

