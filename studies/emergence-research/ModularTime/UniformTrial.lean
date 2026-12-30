import ModularTime.UniformCharge

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

def blend (k : ℕ) (B z : ℝ) : ℝ[X] :=
  C ((B+fee k)⁻¹) * (C B*curve z k + C (fee k)*soften k).comp (C (B⁻¹)*X)

theorem deg_blend (k : ℕ) (B z : ℝ) : (blend k B z).natDegree ≤ k := by
  unfold blend
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp]
  have g := (natDegree_add_le (C B * curve z k) (C (fee k)*soften k)).trans
    (max_le ((natDegree_C_mul_le _ _).trans (degree z k))
      ((natDegree_C_mul_le _ _).trans (soft_degree k)))
  simpa using Nat.mul_le_mul g (degree_one (B⁻¹))

theorem blend_eval (k : ℕ) (B z x : ℝ) :
    (blend k B z).eval x =
      (B*(curve z k).eval (x/B)+fee k*(soften k).eval (x/B))/(B+fee k) := by
  rw [blend,eval_mul,eval_C,eval_comp,eval_mul,eval_C,eval_X,eval_add,eval_mul,eval_C,
    eval_mul,eval_C,← div_eq_inv_mul,← div_eq_inv_mul]

theorem blend_zero (v : 0 < B) (z : ℝ) (k0 : 0 < k) : (blend k B z).eval 0 = 1 := by
  rw [blend_eval,zero_div,constant,soft_zero k0,mul_one,mul_one,div_self (by unfold fee;positivity)]

theorem uniform_law (a : 0 ≤ x) (b : x < B) (j : 0 ≤ z) (k0 : 0 < k) :
    (2*(k:ℝ)+z)^2 * H x ≤ (B+fee k) *
      (1-((blend k B z).eval x)^2+z^2*(x/(B-x))) := by
  have v := a.trans_lt b
  have r : 0 ≤ x/B := div_nonneg a v.le
  have f : x/B < 1 := (div_lt_one v).mpr b
  have t := soft_trade r f j v k0
  have y : x/B/(1-x/B) = x/(B-x) := by field_simp
  rw [mul_div_cancel₀ _ v.ne',loss,y] at t
  rw [blend_eval]
  exact t.trans (combine v (by unfold fee;positivity))

end Joint

end Bandwidth

end ModularTime.Krylov
end
