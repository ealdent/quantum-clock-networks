import ClockFlow.FluxProcess
import ClockFlow.FluxVerdict
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Two records which coexist. The order of tensor factors labels
the two roles. No elapsed interval is part of the definition. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped Kronecker ComplexOrder ComplexConjugate

variable {I : Type*} [Fintype I]
def joint (W : Double I) (B C : Obs I) := (trace (W * (B ⊗ₖ C))).re
def imbalance (W : Double I) (B C : Obs I) := joint W B C - joint W C B
def Balanced (W : Double I) := ∀ x : I × I, W x x = W x.swap x.swap
def exchange (W : Double I) : Edge I := fun i j => 2*(W (i,j) (j,i)).im
def Fits (W : Double I) (A : Edge I) :=
  ∀ B C, Pair B C → imbalance W B C = flux A B C
def diff (W : Double I) (x y : I × I) := W x y - W x.swap y.swap

variable {W : Double I} {A : Edge I}

omit [Fintype I] in
theorem exchange_skew (h : W.IsHermitian) : Skew (exchange W) := by
  intro i j
  rw [exchange,exchange,← h.apply (j,i) (i,j),← starRingEnd_apply,Complex.conj_im]
  ring

theorem joint_sum (W : Double I) (B C : Obs I) :
    joint W B C = ∑ x, ∑ y, (W x y * (B y.1 x.1 * C y.2 x.2)).re := by
  simp [joint,Matrix.trace,Matrix.mul_apply,Complex.re_sum,kroneckerMap_apply]

theorem flipped (W : Double I) (B C : Obs I) :
    joint W C B =
      ∑ x : I × I, ∑ y : I × I, (W x.swap y.swap * (B y.1 x.1 * C y.2 x.2)).re := by
  rw [joint_sum]
  apply Fintype.sum_equiv (Equiv.prodComm I I)
  intro x
  apply Fintype.sum_equiv (Equiv.prodComm I I)
  intro y
  simp [mul_comm]

theorem net_sum (W : Double I) (B C : Obs I) :
    imbalance W B C = ∑ x, ∑ y, (diff W x y * (B y.1 x.1 * C y.2 x.2)).re := by
  rw [imbalance,joint_sum,flipped]
  simp only [diff,sub_mul,Complex.sub_re,sum_sub_distrib]

omit [Fintype I] in
theorem swap_cell (h : W.IsHermitian) {B C : Obs I} (b : B.IsHermitian)
    (c : C.IsHermitian) (i j : I) :
    (diff W (i,j) (j,i) * (B j i * C i j)).re =
      exchange W i j * angle B C i j := by
  have f : W (j,i) (i,j) = conj (W (i,j) (j,i)) := (h.apply _ _).symm
  have g : B j i * C i j = conj (B i j * C j i) := by
    rw [map_mul,← b.apply j i,← c.apply i j]
    rfl
  rw [g]
  simp only [diff,Prod.swap_prod_mk,f,exchange,angle,Complex.mul_re,Complex.sub_re,
    Complex.sub_im,Complex.conj_im,Complex.conj_re]
  ring

theorem swap_sum (h : W.IsHermitian) {B C : Obs I} (b : B.IsHermitian)
    (c : C.IsHermitian) :
    (∑ x : I × I, (diff W x x.swap * (B x.2 x.1 * C x.1 x.2)).re) =
    flux (exchange W) B C := by
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk,swap_cell h b c,flux]

theorem read_exchange (h : W.IsHermitian)
    (support : ∀ x y, y ≠ x.swap → diff W x y = 0)
    {B C : Obs I} (b : B.IsHermitian) (c : C.IsHermitian) :
    imbalance W B C = flux (exchange W) B C := by
  rw [net_sum,← swap_sum h b c]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single x.swap]
  · rfl
  · intro y _ n
    simp [support x y n]
  simp

end ClockFlow.Flux.Record
