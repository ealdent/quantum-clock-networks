import ModularTime.JointOptimum

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

def outside (k : ℕ) (r : ℝ) := (curve 0 k).eval (-r/2)

@[simp] theorem outside_zero (r : ℝ) : outside 0 r = 1 := by simp [outside,curve]
@[simp] theorem outside_one (r : ℝ) : outside 1 r = 1+r := by simp [outside,curve];ring

theorem step_out (k : ℕ) (r : ℝ) :
    outside (k+2) r-outside (k+1) r =
      outside (k+1) r-outside k r+2*r*outside (k+1) r := by
  unfold outside
  rw [curve,eval_sub,eval_mul,eval_sub,eval_ofNat,eval_mul,eval_C,eval_X]
  ring

theorem quadratic (a : 0 ≤ x) (k : ℕ) :
    1+(k:ℝ)^2*x ≤ outside k x ∧
    (2*(k:ℝ)+1)*x ≤ outside (k+1) x-outside k x := by
  induction k with
  | zero => simp
  | succ k h =>
    have t : 1+((k:ℝ)+1)^2*x ≤ outside (k+1) x := by linarith [h.1,h.2]
    push_cast
    refine ⟨t,?_⟩
    rw [step_out]
    have v : 1 ≤ outside (k+1) x := by nlinarith [mul_nonneg (sq_nonneg ((k:ℝ)+1)) a]
    nlinarith [h.2]

theorem secant (a : 0 ≤ x) (b : x ≤ y) (v : 0 < y) (k : ℕ) :
    y*(outside k x-1) ≤ x*(outside k y-1) ∧
    y*(outside (k+1) x-outside k x) ≤ x*(outside (k+1) y-outside k y) := by
  induction k with
  | zero => simp [mul_comm]
  | succ k h =>
    have t : y*(outside (k+1) x-1) ≤ x*(outside (k+1) y-1) := by linarith [h.1,h.2]
    refine ⟨t,?_⟩
    have r : 0 ≤ outside (k+1) y-1 := by
      linarith [(quadratic v.le (k+1)).1,mul_nonneg (sq_nonneg (((k+1:ℕ):ℝ))) v.le]
    have j : outside (k+1) x ≤ outside (k+1) y := by
      have w := t.trans (mul_le_mul_of_nonneg_right b r)
      linarith [le_of_mul_le_mul_left w v]
    rw [step_out,step_out k y]
    linarith [h.2,mul_le_mul_of_nonneg_left j (show 0 ≤ 2*x*y by positivity)]

end Joint

end Bandwidth

end ModularTime.Krylov
end
