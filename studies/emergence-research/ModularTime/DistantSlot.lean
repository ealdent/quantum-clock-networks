import ModularTime.FormBound
import Mathlib.Tactic.Module

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def c : ℂ := ↑(Real.sqrt 2 / 2)
def first (z w : H) := c • (z+w)
def second (z w : H) := c • (z-w)

theorem c_sq : c*c = 1/2 := by
  have p : (Real.sqrt 2/2)*(Real.sqrt 2/2) = 1/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  unfold c
  rw [←Complex.ofReal_mul,p]
  norm_num

theorem c_norm : ‖c‖^2 = 1/2 := by
  rw [sq,← norm_mul,c_sq,norm_div]
  norm_num

theorem inverse_pair_aux {A : Type*} [AddCommGroup A] [Module ℂ A] (z w : A) :
    c • (c • (z+w) + c • (z-w)) = z ∧
    c • (c • (z+w) - c • (z-w)) = w := by
  simp only [smul_add,smul_sub,← mul_smul,c_sq]
  constructor <;> module

theorem inverse_pair (z w : H) :
    first (first z w) (second z w) = z ∧ second (first z w) (second z w) = w :=
  inverse_pair_aux z w

theorem balanced (z w : H) :
    ‖first z w‖^2+‖second z w‖^2 = ‖z‖^2+‖w‖^2 := by
  simp only [first,second,norm_smul,mul_pow,c_norm,norm_add_sq (𝕜 := ℂ),
    norm_sub_sq (𝕜 := ℂ)]
  ring

def rate (x : ℝ) := 1/(2+x)

def residual (D : ℝ) (z w : H) :=
    rate 1 * ‖first z w‖^2 + rate 4 * ‖second z w‖^2 -
      (rate 2 * ‖z‖^2 + rate D * ‖w‖^2)

theorem exact (D : ℝ) (z w : H) :
    residual D z w = (1/4-rate D)*‖w‖^2 + (1/6)*RCLike.re ⟪z,w⟫_ℂ := by
  simp only [residual,first,second,norm_smul,mul_pow,c_norm,norm_add_sq (𝕜 := ℂ),
    norm_sub_sq (𝕜 := ℂ),rate]
  ring

theorem hidden (D : ℝ) (z : H) : residual D z 0 = 0 := by
  simp [exact]

theorem small {D : ℝ} (hd : 4 < D) {z w : H} (h : ‖z‖^2+‖w‖^2 ≤ 2) :
    |residual D z w| ≤ ‖w‖ := by
  have t : rate D ≤ 1/4 := by
    rw [rate,div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have p : 0 ≤ rate D := by unfold rate;positivity
  have b : |RCLike.re ⟪z,w⟫_ℂ| ≤ ‖z‖*‖w‖ :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have q : ‖w‖ ≤ 2 := by nlinarith [sq_nonneg ‖z‖]
  have a : ‖z‖ ≤ 2 := by nlinarith [sq_nonneg ‖w‖]
  rw [exact]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 1/4-rate D by linarith),
    abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 1/6 by norm_num)]
  linarith [mul_nonneg p (sq_nonneg ‖w‖),mul_le_mul_of_nonneg_right a (norm_nonneg w),
    mul_le_mul_of_nonneg_right q (norm_nonneg w),norm_nonneg w]

end ModularTime.Comparison.Probing
end
