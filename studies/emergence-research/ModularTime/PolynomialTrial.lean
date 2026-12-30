import ModularTime.TailCharge

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

def test (k : ℕ) (B z : ℝ) : ℝ[X] :=
  C ((B+C₀ k z)⁻¹) * (C B * (curve z k).comp (C (B⁻¹)*X) + C (C₀ k z))

theorem bound (k : ℕ) (B z : ℝ) : (test k B z).natDegree ≤ k := by
  unfold test
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ (by simp)))
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp]
  simpa only [mul_one] using Nat.mul_le_mul (degree z k) (degree_one (B⁻¹))

theorem eval_test (k : ℕ) (B z x : ℝ) :
    (test k B z).eval x = (B*(curve z k).eval (x/B)+C₀ k z)/(B+C₀ k z) := by
  rw [test,eval_mul,eval_C,eval_add,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,eval_C,
    ← div_eq_inv_mul,← div_eq_inv_mul]

theorem initial (v : 0 < B) (z : ℝ) (k : ℕ) : (test k B z).eval 0 = 1 := by
  rw [eval_test,zero_div,constant,mul_one,div_self (by unfold C₀;positivity)]

theorem pointwise (a : 0 ≤ x) (b : x < B) (j : 0 < z) (k : ℕ) :
    (2*(k:ℝ)+z)^2 * H x ≤ (B+C₀ k z) *
      (1-((test k B z).eval x)^2+z^2*(x/(B-x))) := by
  have v := a.trans_lt b
  have r : 0 ≤ x/B := div_nonneg a v.le
  have f : x/B < 1 := (div_lt_one v).mpr b
  have t := trade r f j v k
  have y : x/B/(1-x/B) = x/(B-x) := by field_simp
  rw [mul_div_cancel₀ _ v.ne',loss,y,mul_assoc (C₀ k z)] at t
  rw [eval_test]
  exact t.trans (blended v (by unfold C₀;positivity))

end Joint

end Bandwidth

end ModularTime.Krylov
end
