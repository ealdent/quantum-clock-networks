import ModularTime.UniformPrice

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

theorem outside_positive (k : ℕ) (a : 0 ≤ x) : 1 ≤ outside k x :=
  (le_add_of_nonneg_right (mul_nonneg (sq_nonneg (k:ℝ)) a)).trans (quadratic a k).1

theorem outside_increasing (k : ℕ) (a : 0 ≤ x) (b : x ≤ y) (v : 0 < y) :
    outside k x ≤ outside k y := by
  have w := (secant a b v k).1.trans
    (mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (outside_positive k v.le)))
  linarith [le_of_mul_le_mul_left w v]

theorem blend_left (k0 : 0 < k) (v : 0 < B) (a : x ≤ 0) :
    1 ≤ (blend k B 0).eval x := by
  have m : x/B ≤ 0 := div_nonpos_of_nonpos_of_nonneg a v.le
  have w : 1 ≤ (curve 0 k).eval (x/B) := by
    have t := outside_positive k (show 0 ≤ -(2*(x/B)) by linarith)
    rwa [outside,show - -(2*(x/B))/2 = x/B by ring] at t
  have l : 1 ≤ (soften k).eval (x/B) := by
    rw [soft_eval,le_div_iff₀ (by linarith [pad_value k0]),one_mul]
    exact outside_increasing _ (pad_pos k0).le (by linarith) (by linarith [pad_pos k0])
  have g : 0 ≤ fee k := by unfold fee;positivity
  rw [blend_eval,le_div_iff₀ (by positivity),one_mul]
  exact add_le_add (le_mul_of_one_le_right v.le w) (le_mul_of_one_le_right g l)

variable {xq : I → ℝ} {b : ℝ} {c d : I → ℂ}

omit [DecidableEq I] in
theorem shift_test (k0 : 0 < k) (v : 0 < B) (h : 0 ≤ s)
    (m : prefixLaw k (energy xq s) c d b) (y : ∑ i, population c i = 1) :
    b^2 ≤ ∑ i, population d i*((blend k B 0).eval (xq i))^2 := by
  let F := blend k B 0
  have D : (F.comp (X-C s)).natDegree ≤ k := by
    rw [natDegree_comp]
    have l : (X-C s).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    simpa using Nat.mul_le_mul (deg_blend k B 0) l
  have t := permits m y _ D
  simp only [eval_comp,eval_sub,eval_X,eval_C,energy,add_sub_cancel_left,
    zero_sub] at t
  have g : 1 ≤ (F.eval (-s))^2 := one_le_pow₀ (blend_left k0 v (neg_nonpos.mpr h))
  exact (le_mul_of_one_le_right (sq_nonneg b) g).trans t

end Joint

end Bandwidth

end ModularTime.Krylov
end
