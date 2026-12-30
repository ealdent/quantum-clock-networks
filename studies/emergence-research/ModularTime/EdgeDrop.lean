import ModularTime.Outside

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

def pad (k : ℕ) : ℝ := 1/(2*(k:ℝ)^2)
def soften (k : ℕ) : ℝ[X] :=
  C ((outside k (pad k))⁻¹)*(curve 0 k).comp (X-C (pad k/2))

theorem pad_pos (h : 0 < k) : 0 < pad k := by unfold pad;positivity
theorem pad_eq (h : 0 < k) : 2*(k:ℝ)^2*pad k = 1 := by unfold pad;field_simp

theorem pad_value (h : 0 < k) : 3/2 ≤ outside k (pad k) := by
  linarith [pad_eq h,(quadratic (pad_pos h).le k).1]

theorem soft_degree (k : ℕ) : (soften k).natDegree ≤ k := by
  have a : (X-C (pad k/2)).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  unfold soften
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp]
  simpa using Nat.mul_le_mul (degree 0 k) a

theorem soft_eval (k : ℕ) (y : ℝ) :
    (soften k).eval y = outside k (pad k-2*y)/outside k (pad k) := by
  unfold soften outside
  rw [eval_mul,eval_C,eval_comp,eval_sub,eval_X,eval_C,← div_eq_inv_mul]
  ring_nf

theorem soft_zero (h : 0 < k) : (soften k).eval 0 = 1 := by
  rw [soft_eval,mul_zero,sub_zero,div_self (by linarith [pad_value h])]

theorem soft_low (h : 0 < k) (a : 0 ≤ y) (u : 4*(k:ℝ)^2*y ≤ 1) :
    4*(k:ℝ)^2*y ≤ 3*(1-((soften k).eval y)^2) := by
  have p := pad_pos h
  have b := pad_value h
  have v : 0 < outside k (pad k) := by linarith
  have g : 0 ≤ pad k-2*y := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(k:ℝ)^2 by positivity)
    linarith [pad_eq h]
  have r := (secant g (by linarith) p k).1
  have j : 0 ≤ (soften k).eval y := by
    rw [soft_eval]
    exact div_nonneg (by linarith [(quadratic g k).1,mul_nonneg (sq_nonneg (k:ℝ)) g]) v.le
  have t : (soften k).eval y ≤ 1-4*(k:ℝ)^2*y/3 := by
    rw [soft_eval,div_le_iff₀ v]
    apply le_of_mul_le_mul_left _ p
    have e := congrArg (fun z => z*y*outside k (pad k)) (pad_eq h)
    dsimp at e
    linarith [mul_le_mul_of_nonneg_right b a]
  nlinarith [show 0 ≤ 4*(k:ℝ)^2*y by positivity]

theorem soft_high (h : 0 < k) (b : y ≤ 1) (u : 1 ≤ 4*(k:ℝ)^2*y) :
    1 ≤ 3*(1-((soften k).eval y)^2) := by
  have p := pad_pos h
  have v : 0 < outside k (pad k) := by linarith [pad_value h]
  have g : 0 ≤ y-pad k/2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*(k:ℝ)^2 by positivity)
    linarith [pad_eq h]
  obtain ⟨θ,w,_,_,a,_,_,r,_⟩ := params g (by linarith)
  have j : |(soften k).eval y| ≤ 2/3 := by
    rw [soft_eval,outside,show -(pad k-2*y)/2 = y-pad k/2 by ring,
      evaluate a r,wave,zero_mul,zero_mul,sub_zero,abs_div,abs_of_pos v,div_le_iff₀ v]
    linarith [abs_cos_le_one (k*θ),pad_value h]
  nlinarith [sq_abs ((soften k).eval y),abs_nonneg ((soften k).eval y)]

end Joint

end Bandwidth

end ModularTime.Krylov
end
