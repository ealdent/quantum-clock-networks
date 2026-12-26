import ClockFlow.CostLocal
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Two unordered positive costs. Their sum determines an excited
ray and a stationary ground space. The individual costs have no
common eigenvector when N is at least two. -/
noncomputable section
namespace ClockFlow.Rungs
open Matrix Finset
open scoped ComplexOrder
variable {N : ℕ}

def excess (N : ℕ) := (N:ℂ) • (1 : Op N) - cost N
def other (N : ℕ) := excess N + flat N
def ground (N : ℕ) : Op N := 1 - flat N
def density (N : ℕ) : Op N := ((N:ℝ)-1)⁻¹ • ground N

theorem resolved (N : ℕ) : cost N + other N = (N:ℂ) • (1 : Op N) + flat N := by
  unfold other excess
  abel

theorem cost_sign (h : 0 < N) : (cost N).PosSemidef ∧ ¬ (cost N).PosDef := by
  constructor
  · exact PosSemidef.diagonal (fun _ => Nat.cast_nonneg _)
  rw [cost,posDef_diagonal_iff]
  intro e
  have v := e ⟨0,h⟩
  simp at v

theorem excess_pos (N : ℕ) : (excess N).PosDef := by
  have h : excess N = diagonal (fun i : Fin N => (N:ℂ)-i.val) := by
    ext i j
    by_cases g : i=j <;> simp [excess,cost,g]
  rw [h]
  apply PosDef.diagonal
  intro i
  rw [sub_pos]
  exact Nat.cast_lt.mpr i.isLt

theorem flat_herm (N : ℕ) : (flat N).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp [flat]

theorem flat_sq (h : 0 < N) : flat N * flat N = flat N := by
  apply (flat_test h _).mpr
  intro i
  simp [flat,mul_inv_cancel₀ (by exact_mod_cast h.ne' : (N:ℂ) ≠ 0)]

theorem flat_trace (h : 0 < N) : (flat N).trace = 1 := by
  simp [trace,flat,mul_inv_cancel₀ (by exact_mod_cast h.ne' : (N:ℂ) ≠ 0)]

theorem flat_pos (h : 0 < N) : (flat N).PosSemidef := by
  have w := posSemidef_conjTranspose_mul_self (flat N)
  rwa [(flat_herm N).eq,flat_sq h] at w

theorem other_pos (h : 0 < N) : (other N).PosDef :=
  (excess_pos N).add_posSemidef (flat_pos h)

theorem ground_projection (h : 0 < N) :
    (ground N).PosSemidef ∧ ground N * ground N = ground N ∧
    flat N * ground N = 0 ∧ ground N * flat N = 0 := by
  have herm : (ground N).IsHermitian := isHermitian_one.sub (flat_herm N)
  have right : ground N * flat N = 0 := by rw [ground,sub_mul,one_mul,flat_sq h,sub_self]
  have left : flat N * ground N = 0 := by rw [ground,mul_sub,mul_one,flat_sq h,sub_self]
  have sq : ground N * ground N = ground N := by
    conv_lhs => rhs; rw [ground]
    rw [mul_sub,mul_one,right,sub_zero]
  have w := posSemidef_conjTranspose_mul_self (ground N)
  rw [herm.eq,sq] at w
  exact ⟨w,sq,left,right⟩

theorem stationary (h : 1 < N) :
    (density N).PosSemidef ∧ (density N).trace = 1 ∧
    (cost N + other N)*density N = (N:ℂ) • density N ∧
    density N*(cost N + other N) = (N:ℂ) • density N := by
  obtain ⟨g,_,l,r⟩ := ground_projection (show 0<N by omega)
  have u : (1:ℝ) < N := by exact_mod_cast h
  refine ⟨g.smul (inv_nonneg.mpr (sub_nonneg.mpr u.le)),?_,?_,?_⟩
  · have z : (N:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
    rw [density,trace_smul,ground,trace_sub,trace_one,Fintype.card_fin,
      flat_trace (by omega),Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_one,inv_mul_cancel₀ z]
  · have w : flat N * density N = 0 := by rw [density,Matrix.mul_smul,l,smul_zero]
    rw [resolved,add_mul,Matrix.smul_mul,one_mul,w,add_zero]
  have w : density N * flat N = 0 := by rw [density,Matrix.smul_mul,r,smul_zero]
  rw [resolved,mul_add,Matrix.mul_smul,mul_one,w,add_zero]

end ClockFlow.Rungs
