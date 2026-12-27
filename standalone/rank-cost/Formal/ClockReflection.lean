import Formal.ClockFidelity

/-!
Finite two-outcome observables. A self-adjoint involution gives two
orthogonal outcomes. Commuting observables give a joint measurement.
All norms here are squared norms on the complete product basis.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Bell
open Readout

variable {X : Type} [Fintype X]

open scoped ComplexConjugate

structure Test (X : Type) [Fintype X] where
  act : (X → ℂ) →ₗ[ℂ] (X → ℂ)
  herm : ∀ u v, dot (act u) v = dot u (act v)
  square : ∀ u, act (act u) = u

def Together (A B : Test X) := ∀ u, A.act (B.act u) = B.act (A.act u)
variable (A B : Test X) (u v : X → ℂ)

theorem preserves : weight (A.act u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,← dot_self,A.herm,A.square]

theorem Together.symm {A B : Test X} (k : Together A B) : Together B A :=
  fun w => (k w).symm

def joint (k : Together A B) : Test X where
  act := A.act.comp B.act
  herm x y := by rw [LinearMap.comp_apply,A.herm,B.herm,← k]; rfl
  square x := by
    simp only [LinearMap.comp_apply]
    rw [k (A.act (B.act x)),A.square,B.square]

def avg := (dot u (A.act u)).re
def yes := fun x => (u x + A.act u x) / 2
def no := fun x => (u x - A.act u x) / 2

theorem split_yes : yes A u = (2:ℂ)⁻¹ • (u + A.act u) := by
  funext x; simp only [yes,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul]

theorem split_no : no A u = (2:ℂ)⁻¹ • (u - A.act u) := by
  funext x; simp only [no,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_inv_mul]

theorem branches : yes A u + no A u = u ∧ A.act (yes A u) = yes A u ∧
    A.act (no A u) = -no A u := by
  refine ⟨?_,?_,?_⟩
  · funext x; simp only [yes,no,Pi.add_apply]; ring
  · rw [split_yes,map_smul,map_add,A.square,add_comm]
  rw [split_no,map_smul,map_sub,A.square,← neg_sub u,smul_neg]

theorem disjoint : dot (yes A u) (no A u) = 0 := by
  have k := A.herm (yes A u) (no A u)
  rw [(branches A u).2.1,(branches A u).2.2] at k
  have b : dot (yes A u) (-no A u) = -dot (yes A u) (no A u) := by
    simp only [dot,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rw [b] at k
  linear_combination k / 2

theorem minus :
    4 * weight (no A u) = weight u + weight u - 2 * avg A u := by
  have k := difference u (A.act u) 1
  rw [preserves A u,map_one,map_one,one_mul,one_mul,A.herm] at k
  simp only [one_mul] at k
  rw [avg,← k,weight,weight,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [no,Complex.normSq_div]
  norm_num
  ring

theorem plus :
    4 * weight (yes A u) = weight u + weight u + 2 * avg A u := by
  have k := difference u (A.act u) (-1)
  rw [preserves A u,Complex.normSq_neg,map_one,map_neg,map_one,
    one_mul,neg_one_mul,A.herm,Complex.neg_re] at k
  simp only [neg_one_mul,sub_neg_eq_add,mul_neg] at k
  rw [avg,← k,weight,weight,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [yes,Complex.normSq_div]
  norm_num
  ring

theorem conserved : weight (yes A u) + weight (no A u) = weight u ∧
    weight (yes A u) - weight (no A u) = avg A u := by
  constructor <;> linarith [plus A u,minus A u]

end ClockNetwork.Bell
