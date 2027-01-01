import ADMFields

/-!
# Radial weight coefficients

The recurrence comes from (1 + B t²) w' = −B t w with w(0) = 1.
The construction only needs a commutative real algebra.
-/
noncomputable section
namespace ADM.DustSeries
variable {A : Type} [CommRing A] [Algebra ℝ A]

def weight (B : A) : ℕ → A
  | 0 => 1
  | 1 => 0
  | n + 2 => (-((n : ℝ) + 1) / ((n : ℝ) + 2)) • (B * weight B n)

@[simp] theorem weight_0 (B : A) : weight B 0 = 1 := rfl
@[simp] theorem weight_1 (B : A) : weight B 1 = 0 := rfl

theorem weight_succ_succ (B : A) (n : ℕ) :
    weight B (n + 2) = (-((n : ℝ) + 1) / ((n : ℝ) + 2)) • (B * weight B n) := rfl

@[simp] theorem weight_zero (n : ℕ) : weight (0 : A) (n + 1) = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [weight_succ_succ, zero_mul, smul_zero]

theorem weight_step (B : A) (n : ℕ) :
    ((n : ℝ) + 2) • weight B (n + 2) = -(((n : ℝ) + 1) • (B * weight B n)) := by
  rw [weight_succ_succ, smul_smul, mul_div_cancel₀ _ (by positivity), neg_smul]

#print axioms weight_succ_succ
#print axioms weight_zero
#print axioms weight_step
end ADM.DustSeries
