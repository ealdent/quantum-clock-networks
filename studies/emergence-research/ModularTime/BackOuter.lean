import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def outer (v x : H) := ⟪v,x⟫_ℂ • v

def dyad (v : H) : H →ₗ[ℂ] H where
  toFun := outer v
  map_add' _ _ := by simp [outer,inner_add_right,add_smul]
  map_smul' _ _ := by simp [outer,inner_smul_right,mul_smul]

theorem outer_sym (v x y : H) :
    ⟪outer v x,y⟫_ℂ=⟪x,outer v y⟫_ℂ := by
  rw [outer,outer,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem outer_eval (v x : H) : ⟪x,outer v x⟫_ℂ=(‖⟪x,v⟫_ℂ‖^2:ℝ) := by
  rw [outer,inner_smul_right,← inner_conj_symm v x,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

variable {I : Type*} [Fintype I]
def block (v : I → H) (a : I → ℝ) : H →ₗ[ℂ] H := ∑ i, (a i:ℂ) • dyad (v i)

theorem block_at (v : I → H) (a : I → ℝ) (x : H) :
    block v a x = ∑ i, (a i:ℂ) • outer (v i) x := by
  simp [block,LinearMap.sum_apply,dyad]

theorem block_sym (v : I → H) (a : I → ℝ) (x y : H) :
    ⟪block v a x,y⟫_ℂ=⟪x,block v a y⟫_ℂ := by
  rw [block_at,block_at,sum_inner,inner_sum]
  simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,outer_sym]

theorem block_eval (v : I → H) (a : I → ℝ) (x : H) :
    ⟪x,block v a x⟫_ℂ= (↑(∑ i, a i * ‖⟪x,v i⟫_ℂ‖^2) : ℂ) := by
  rw [block_at,inner_sum,Complex.ofReal_sum]
  simp only [inner_smul_right,outer_eval,Complex.ofReal_mul]

theorem trace_square [FiniteDimensional ℂ H] (v : I → H) (a : I → ℝ) :
    ∑ j, (‖block v a (stdOrthonormalBasis ℂ H j)‖^2:ℝ) =
      ∑ i, a i * ∑ k, a k * ‖⟪v i,v k⟫_ℂ‖^2 := by
  let e := stdOrthonormalBasis ℂ H
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  calc
    _ = ∑ j, ∑ i, (a i:ℂ)*⟪v i,e j⟫_ℂ*⟪e j,block v a (v i)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      have b := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (block v a (e j))
      rw [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at b
      rw [← b]
      conv_lhs => rhs;rw [block_at]
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_smul_right,outer,inner_smul_right,block_sym]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum,e.sum_inner_mul_inner,block_eval,Complex.ofReal_mul]

end ModularTime.ReturnTest

