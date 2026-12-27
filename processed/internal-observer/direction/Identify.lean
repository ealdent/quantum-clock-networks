import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A complex linear model can be represented over the reals, with transpose
   equal to the real representation of conjugate transpose. The spaces may
   have different dimensions. -/
namespace Identify
open Matrix

variable {J L R : Type} [Fintype J] [Fintype L] [Fintype R] [DecidableEq J]

/-- Matrix elements of an unknown cross term on an invariant subspace. -/
theorem compression {l : Matrix L J ℝ} {r : Matrix R J ℝ}
    {T : Matrix R L ℝ} {K : Matrix J J ℝ} {p q : ℝ}
    (ll : lᵀ * l = p • (1 : Matrix J J ℝ)) (rr : rᵀ * r = q • (1 : Matrix J J ℝ))
    (left : Tᵀ * r = l * K) (right : T * l = r * K) :
    p • Kᵀ = q • K := by
  calc
    p • Kᵀ = (lᵀ * (l * K))ᵀ := by
      rw [← Matrix.mul_assoc, ll, Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul]
    _ = (lᵀ * (Tᵀ * r))ᵀ := by rw [left]
    _ = rᵀ * (T * l) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = q • K := by rw [right, ← Matrix.mul_assoc, rr, Matrix.smul_mul, Matrix.one_mul]

/-- The energy matrix need not be calibrated. Unequal weights with no opposite
    sign force both cross terms to vanish on the two projections. -/
theorem rigid {l : Matrix L J ℝ} {r : Matrix R J ℝ}
    {T : Matrix R L ℝ} {K : Matrix J J ℝ} {p q : ℝ}
    (gap : p^2 ≠ q^2)
    (ll : lᵀ * l = p • (1 : Matrix J J ℝ)) (rr : rᵀ * r = q • (1 : Matrix J J ℝ))
    (left : Tᵀ * r = l * K) (right : T * l = r * K) :
    K = 0 ∧ T * l = 0 ∧ Tᵀ * r = 0 := by
  have h := compression ll rr left right
  have h0 : K = 0 := by
    ext i j
    have u := congrFun (congrFun h i) j
    have v := congrFun (congrFun h j) i
    simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at u v
    rw [Matrix.zero_apply]
    apply (mul_eq_zero.mp (show (p^2-q^2)*K i j = 0 by
      linear_combination p*v + q*u)).resolve_left (sub_ne_zero.mpr gap)
  simp [h0] at left right
  exact ⟨h0, right, left⟩

/-- Two cue sectors expose a whole column pair of the hidden interaction. -/
theorem span (x y : ℝ) (h : 20*x+14*y = 0) (k : 14*x+20*y = 0) : x = 0 ∧ y = 0 :=
  ⟨by linarith, by linarith⟩

theorem stability (x y : ℝ) :
    36*(x^2+y^2) ≤ (20*x+14*y)^2 + (14*x+20*y)^2 := by
  nlinarith [sq_nonneg (x+y)]

theorem sharp (x : ℝ) :
    36*(x^2+(-x)^2) = (20*x+14*(-x))^2 + (14*x+20*(-x))^2 := by ring

#print axioms compression
#print axioms rigid
#print axioms span
#print axioms stability
#print axioms sharp
end Identify
