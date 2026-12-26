import ClockFlow.RaySlices

/-! Mass of entries with just one occurrence of a distinguished basis
index. Such entries see the whole relative phase on this one ray. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Finset
open scoped ComplexConjugate
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [DecidableEq I]

def strip (m : I) (P : Panel I) (u v : Cell I) : ℝ :=
  if m=u.1 ∧ m≠u.2 ∧ m≠v.1 ∧ m≠v.2 then ‖P u v‖^2 else 0

def mass (i : I) (P : Panel I) := ∑ u, ∑ v, strip i P u v

omit [Fintype I] in
theorem inclusion (i j k l : I) (P : Panel I) :
    let x := ‖P (i,j) (k,l)‖^2
    x - (if i=j then x else 0) - (if i=k then x else 0) - (if i=l then x else 0)
      + (if i=j then if i=k then if i=l then 2*x else 0 else 0 else 0) ≤
    strip i P (i,j) (k,l) := by
  simp only [strip,true_and]
  split_ifs <;> first | linarith [sq_nonneg ‖P (i,j) (k,l)‖] | tauto

theorem exclusion (i : I) (P : Panel I) :
    (∑ j, row P (i,j)) - row P (i,i) -
      (∑ j, ∑ l, ‖P (i,j) (i,l)‖^2) - (∑ j, ∑ k, ‖P (i,j) (k,i)‖^2)
      + 2*‖P (i,i) (i,i)‖^2 ≤ mass i P := by
  have h := sum_le_sum (s := univ) fun j _ =>
    sum_le_sum (s := univ) fun k _ => sum_le_sum (s := univ) fun l _ => inclusion i j k l P
  rw [mass,Fintype.sum_prod_type,sum_eq_single i (f := fun x => ∑ j, ∑ v, strip i P (x,j) v)]
  · simp only [row,Fintype.sum_prod_type]
    simpa only [sum_sub_distrib,sum_add_distrib,sum_ite_irrel,sum_const_zero,sum_ite_eq,
      mem_univ,if_true] using h
  · intro j _ ne
    simp [strip,Ne.symm ne]
  · simp

theorem arithmetic {a b N p : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) (n : N=a*b) (h : p ≤ 1) :
    ((a-1)*(b-1) + 2*(1-p)^2) / N^2 ≤
      1/N - p/(N*a) - a*p/N^2 - 1/N^2 + 2*(p/N)^2 := by
  rw [n]
  have u : 0 < a := by linarith
  have v : 0 < b := by linarith
  field_simp
  nlinarith only [mul_nonneg (show 0 ≤ a+b-4 by linarith) (sub_nonneg.mpr h)]

namespace Basis
variable (T : Basis I A B)

theorem mass_lb (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B) (i : I) :
    (((Fintype.card A:ℝ)-1)*(Fintype.card B-1) + 2*(1-T.part (i,i))^2) /
    (Fintype.card I:ℝ)^2 ≤ mass i T.panel := by
  have e := exclusion i T.panel
  rw [T.row_sum a b,T.power,T.parallel_weight,T.crossed_weight,T.diag,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at e
  exact (arithmetic (by exact_mod_cast a) (by exact_mod_cast b)
    (by exact_mod_cast T.dim) (T.part_bound i i)).trans e

omit [DecidableEq I] in
theorem both_swap (u v : Cell I) : T.panel u.swap v.swap = conj (T.panel u v) := by
  unfold panel
  rw [← Equiv.sum_comp (Equiv.prodComm A A) (fun p => T.v p u.swap * conj (T.v p v.swap))]
  simp [T.swap,map_sum]

end Basis
end ClockFlow.PhaseOrbit
