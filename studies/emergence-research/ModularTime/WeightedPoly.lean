import ModularTime.CapLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Joint
variable {k : ℕ} {x y z B w s θ : ℝ}

/-- The polynomial T_k(1-2y) - 2zy U_{k-1}(1-2y), by recurrence. -/
def curve (z : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1-C (2*(1+z))*X
  | n+2 => (2-C 4*X)*curve z (n+1)-curve z n

theorem degree_one (c : ℝ) : (C c * X).natDegree ≤ 1 :=
  (natDegree_C_mul_le _ _).trans (by simp)

theorem degree (z : ℝ) (k : ℕ) : (curve z k).natDegree ≤ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [curve]
  | one =>
    rw [curve]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (degree_one _))
  | more n a b =>
    have g : (2-C (4:ℝ)*X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by norm_num) (degree_one _))
    rw [curve]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · omega
    omega

theorem constant (z : ℝ) (k : ℕ) : (curve z k).eval 0 = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [curve]
  | one => simp [curve]
  | more n a b => simp [curve,a,b];norm_num

def wave (z w t : ℝ) := cos t-z*w*sin t

theorem recurrence (z w u θ : ℝ) :
    wave z w (u+θ) = 2*cos θ*wave z w u - wave z w (u-θ) := by
  rw [wave,wave,wave,cos_add,cos_sub,sin_add,sin_sub]
  ring

theorem evaluate (h : cos θ = 1-2*y) (b : w*sin θ = 2*y) (z : ℝ) (k : ℕ) :
    (curve z k).eval y = wave z w (k*θ) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [curve,wave]
  | one =>
    simp only [curve,eval_sub,eval_one,eval_mul,eval_C,eval_X,Nat.cast_one,one_mul,wave,h]
    linear_combination z*b
  | more n a v =>
    rw [curve,eval_sub,eval_mul,eval_sub,eval_ofNat,eval_mul,eval_C,eval_X,a,v]
    have r := recurrence z w (((n+1:ℕ):ℝ)*θ) θ
    rw [show ((n+2:ℕ):ℝ)*θ = ((n+1:ℕ):ℝ)*θ+θ by push_cast;ring, r,
      show ((n+1:ℕ):ℝ)*θ-θ = (n:ℝ)*θ by push_cast;ring,h]
    ring

theorem defect (z w t : ℝ) :
    1-wave z w t^2+z^2*w^2 = (sin t+z*w*cos t)^2 := by
  unfold wave
  linear_combination -(1+z^2*w^2)*(sin_sq_add_cos_sq t)

end Joint

end Bandwidth

end ModularTime.Krylov
end
