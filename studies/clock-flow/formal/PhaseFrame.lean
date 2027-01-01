import ClockFlow.PhaseBudget
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Local matrix units in a completely arbitrary product basis.
Orthogonality of the rows and normalization of the columns suffice. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open scoped ComplexConjugate
open Finset
variable {I A B J : Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype J]

theorem bilinear (X Y : A → I → ℂ) (c d : A → ℂ) :
    (∑ i, (∑ a, c a * X a i) * conj (∑ b, d b * Y b i)) =
    ∑ a, ∑ b, c a * conj (d b) * ∑ i, X a i * conj (Y b i) := by
  simp only [map_sum,map_mul,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring

theorem squares [DecidableEq J] (V : J → I → ℂ) (r : ℝ)
    (orth : ∀ a b, ∑ i, V a i * conj (V b i) = if a=b then (r:ℂ) else 0) (c : J → ℂ) :
    ∑ i, ‖∑ a, c a*V a i‖^2 = r * ∑ a, ‖c a‖^2 := by
  have h := bilinear V V c c
  simp only [orth,mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,← sum_mul] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_mul, Complex.ofReal_sum,mul_comm (r:ℂ)] using h

structure Basis (I A B : Type*) [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] where
  u : A → B → I → ℂ
  dim : Fintype.card I = Fintype.card A * Fintype.card B
  unit : ∀ i, ∑ a, ∑ b, ‖u a b i‖^2 = 1
  dual : ∀ a b c d,
    ∑ i, u a b i * conj (u c d i) = if a=c ∧ b=d then 1 else 0

namespace Basis
variable [DecidableEq A] [DecidableEq B] (T : Basis I A B)

def v (p : A × A) (x : Cell I) := ∑ b, conj (T.u p.1 b x.1) * T.u p.2 b x.2

theorem pair (a c e f : A) (i : I) :
    (∑ j, T.v (a,c) (i,j) * conj (T.v (e,f) (i,j))) =
      if c=f then ∑ b, conj (T.u a b i) * T.u e b i else 0 := by
  unfold v
  rw [bilinear (T.u c) (T.u f) (fun b => conj (T.u a b i)) (fun b => conj (T.u e b i))]
  by_cases h : c=f
  · subst f; simp [T.dual]
  simp [T.dual,h]

theorem orth (p q : A × A) :
    ∑ x, T.v p x * conj (T.v q x) =
      if p=q then ((Fintype.card B:ℝ):ℂ) else 0 := by
  rcases p with ⟨a,c⟩
  rcases q with ⟨e,f⟩
  rw [Fintype.sum_prod_type]
  simp only [T.pair]
  by_cases d : c=f
  · subst f
    simp only [if_true]
    rw [sum_comm]
    simp_rw [mul_comm (conj _),T.dual]
    by_cases h : a=e
    · simp [h]
    simp [h,Ne.symm h]
  simp [d]

theorem swap (p : A × A) (x : Cell I) :
    T.v p.swap x.swap = conj (T.v p x) := by
  simp [v,map_sum,map_mul,mul_comm]

def part (x : Cell I) := ∑ p, ‖T.v p x‖^2

theorem part_swap (x : Cell I) : T.part x.swap = T.part x := by
  unfold part
  rw [← Equiv.sum_comp (Equiv.prodComm A A) (fun p => ‖T.v p x.swap‖^2)]
  simp only [Equiv.prodComm_apply,T.swap,RCLike.norm_conj]

theorem part_row (i : I) : ∑ j, T.part (i,j) = Fintype.card A := by
  have e (a c : A) : ∑ j, ‖T.v (a,c) (i,j)‖^2 = ∑ b, ‖T.u a b i‖^2 := by
    have h := T.pair a c a c i
    simp only [if_true,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_sum] at h
    exact Complex.ofReal_injective h
  unfold part
  rw [sum_comm,Fintype.sum_prod_type]
  simp only [e,sum_const,nsmul_eq_mul,card_univ,← mul_sum,T.unit,mul_one]

theorem part_col (j : I) : ∑ i, T.part (i,j) = Fintype.card A := by
  rw [← T.part_row j]
  exact sum_congr rfl fun i _ => T.part_swap (j,i)

theorem part_bound (i j : I) : T.part (i,j) ≤ 1 := by
  unfold part
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, ∑ c, (∑ b, ‖T.u a b i‖^2) * (∑ b, ‖T.u c b j‖^2) := by
      refine sum_le_sum fun a _ => sum_le_sum fun c _ => ?_
      have h := norm_sum_le univ (fun b => conj (T.u a b i) * T.u c b j)
      simp only [norm_mul,RCLike.norm_conj] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (sum_mul_sq_le_sq_mul_sq univ (fun b => ‖T.u a b i‖) (fun b => ‖T.u c b j‖))
    _ = _ := by simp only [← mul_sum, T.unit, mul_one]

end Basis
end ClockFlow.PhaseOrbit
