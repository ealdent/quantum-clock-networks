import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ModularTime.Fifth
open Finset
open scoped ComplexConjugate

variable {n : ℕ}
abbrev Index (n : ℕ) := Fin (n+1)
abbrev Mat (n : ℕ) := Matrix (Index n) (Index n) ℂ

def pair (u j : Index n) : Index n := ⟨u.val-j.val,by omega⟩

def Paired (D : Mat n) := ∀ u j, 0 < j → j < u →
    D u j * D j 0 + D u (pair u j) * D (pair u j) 0 = 0

structure Batch (D : Mat n) (z : ℕ → ℂ) (X : Mat n) : Prop where
  lower : ∀ u j, j < u → X u j = D u j * z (u.val-j.val)
  diagonal : ∀ u, X u u = 0
  sym : ∀ u j, X j u = conj (X u j)

variable {D X : Mat n} {z : ℕ → ℂ}

def term (X : Mat n) (u j : Index n) := X 0 u * (X u j * X j 0)

def down (X : Mat n) (u j : Index n) := if 0 < j ∧ j < u then term X u j else 0

namespace Batch

theorem split (b : Batch D z X) (c : Paired D) {u j : Index n} (p : 0 < j) (q : j < u) :
    term X u j + term X u (pair u j) = 0 := by
  have pp : 0 < j.val := p
  have qq : j.val < u.val := q
  have k : 0 < pair u j := by change 0 < u.val-j.val; omega
  have l : pair u j < u := by change u.val-j.val < u.val; omega
  have e : u.val - (pair u j).val = j.val := by unfold pair; dsimp; omega
  rw [term,term,b.lower u j q,b.lower j 0 p,b.lower u _ l,b.lower _ 0 k,e]
  simp only [Fin.val_zero,Nat.sub_zero,show (pair u j).val = u.val-j.val by rfl]
  calc
    _ = X 0 u * z (u.val-j.val) * z j.val *
        (D u j * D j 0 + D u (pair u j) * D (pair u j) 0) := by ring
    _ = 0 := by rw [c u j p q,mul_zero]

theorem sum_down (b : Batch D z X) (c : Paired D) (u : Index n) :
    ∑ j, down X u j = 0 := by
  unfold down
  rw [← sum_filter]
  refine sum_involution (fun j _ => pair u j) ?_ ?_ ?_ ?_
  · intro j h
    exact b.split c (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  · intro j h nz he
    have k := b.split c (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
    change pair u j = j at he
    rw [he,← two_mul] at k
    exact nz ((mul_eq_zero.mp k).resolve_left (by norm_num))
  · intro j h
    have t := (mem_filter.mp h).2
    have pp : 0 < j.val := t.1
    have qq : j.val < u.val := t.2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change 0 < u.val-j.val ∧ u.val-j.val < u.val
    omega
  intro j h
  have t := (mem_filter.mp h).2
  have qq : j.val < u.val := t.2
  apply Fin.ext
  unfold pair
  dsimp
  omega

theorem pieces (b : Batch D z X) (u j : Index n) :
    term X u j = down X u j + conj (down X j u) := by
  by_cases p : u = 0
  · simp [term,down,p,b.diagonal]
  by_cases q : j = 0
  · simp [term,down,q,b.diagonal]
  have a := Fin.pos_iff_ne_zero.mpr p
  have d := Fin.pos_iff_ne_zero.mpr q
  rcases lt_trichotomy j u with w|w|w
  · simp [down,a,d,w,not_lt.mpr w.le]
  · simp [term,down,w,b.diagonal]
  simp only [down,a,d,true_and,w,if_true,if_neg (not_lt.mpr w.le),zero_add,
    term,map_mul,← b.sym]
  ring

theorem cubic (b : Batch D z X) (c : Paired D) : (X^3) 0 0 = 0 := by
  have k : (X^3) 0 0 = ∑ u, ∑ j, term X u j := by
    rw [show X^3 = X*(X*X) by rw [← pow_two,← pow_succ']]
    simp_rw [Matrix.mul_apply,mul_sum,term]
  rw [k]
  simp_rw [b.pieces,sum_add_distrib,b.sum_down c,sum_const_zero,zero_add]
  rw [sum_comm]
  simp only [← map_sum,b.sum_down c,map_zero,sum_const_zero]

end Batch
end ModularTime.Fifth

