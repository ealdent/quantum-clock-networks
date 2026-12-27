import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The projection onto each exact output support contributes a nonnegative
weight. Its contribution is counted whenever the tested target intersects
that support. Loss is counted for every nonempty target.
-/
noncomputable section
namespace ClockReturn
open Finset Relation

variable {V : Type} [Fintype V] [DecidableEq V]

structure Report (V : Type) [Fintype V] [DecidableEq V] where
  loss : Finset V → ℝ
  mass : Finset V → Finset V → ℝ
  lossPos : ∀ S, 0 ≤ loss S
  massPos : ∀ S R, 0 ≤ mass S R

def count (R T : Finset V) (p : ℝ) : ℝ := if Disjoint R T then 0 else p

def G (r : Report V) (S T : Finset V) : ℝ := ∑ R, count R T (r.mass S R)
def D (r : Report V) (S T : Finset V) : ℝ := r.loss S + G r S T

variable (r s : Report V)

omit [Fintype V] in
theorem countPos (R T : Finset V) (p : ℝ) (h : 0 ≤ p) :
    0 ≤ count R T p := by
  unfold count
  split <;> simp [h]

theorem mono (S T U : Finset V) (sub : T ⊆ U) : D r S T ≤ D r S U := by
  unfold D G
  apply add_le_add_left
  refine sum_le_sum fun a _ => ?_
  by_cases h : Disjoint a U
  · simp [count, h, Disjoint.mono_right sub h]
  have hp := r.massPos S a
  simp only [count, h, if_false]
  split <;> simp [hp]

theorem coverOne (S T R : Finset V) :
    count R T (r.mass S R) ≤ ∑ j ∈ T, count R {j} (r.mass S R) := by
  have hp := r.massPos S R
  by_cases h : Disjoint R T
  · rw [count, if_pos h]
    exact sum_nonneg (fun j _ => countPos _ _ _ hp)
  obtain ⟨j,hj,hjt⟩ := Finset.not_disjoint_iff.mp h
  have u : count R {j} (r.mass S R) = count R T (r.mass S R) := by
    simp [count,h,hj]
  rw [← u]
  exact single_le_sum (f := fun k => count R {k} (r.mass S R))
    (fun k _ => countPos _ _ _ hp) hjt

theorem cover (S T : Finset V) (ht : T.Nonempty) :
    D r S T ≤ ∑ j ∈ T, D r S {j} := by
  unfold D G
  rw [sum_add_distrib, sum_comm (s := T) (t := univ)]
  obtain ⟨j,hj⟩ := ht
  exact add_le_add
    (single_le_sum (f := fun _ => r.loss S) (fun _ _ => r.lossPos S) hj)
    (sum_le_sum (fun a _ => coverOne r S T a))

/-- The reverse representation and the complementary cut equality follow
    from the two matrix identities in Overlap.lean. -/
structure Pair (r s : Report V) : Prop where
  reverse : ∀ S T, D r S T = D s T S
  balanced : ∀ S, D r S Sᶜ = D r Sᶜ S

variable {r s} (h : Pair r s)
include h

theorem blockLower (S T : Finset V) (i j : V) (hi : i ∈ S) (hj : j ∈ T) :
    D r {i} {j} ≤ D r S T := by
  rw [h.reverse, h.reverse S T]
  refine (mono s _ _ _ (singleton_subset_iff.mpr hi)).trans ?_
  rw [← h.reverse, ← h.reverse]
  exact mono r _ _ _ (singleton_subset_iff.mpr hj)

theorem blockUpper (S T : Finset V) (hs : S.Nonempty) (ht : T.Nonempty) :
    D r S T ≤ ∑ i ∈ S, ∑ j ∈ T, D r {i} {j} := by
  rw [h.reverse]
  refine (cover s T S hs).trans (sum_le_sum fun i _ => ?_)
  rw [← h.reverse]
  exact cover r _ _ ht

theorem cut (S : Finset V) (i j : V) (hi : i ∈ S) (hj : j ∈ Sᶜ) :
    D r {i} {j} ≤ ∑ x ∈ Sᶜ, ∑ y ∈ S, D r {x} {y} := by
  exact (blockLower h S Sᶜ i j hi hj).trans
    ((h.balanced S).le.trans (blockUpper h _ _ ⟨j,hj⟩ ⟨i,hi⟩))

theorem twoLabs (S : Finset V) : G r S Sᶜ - G r Sᶜ S = r.loss Sᶜ - r.loss S := by
  have e := h.balanced S
  unfold D at e
  linarith

theorem twoLabsLoss (S : Finset V) (α : ℝ) (b : r.loss Sᶜ ≤ α*(1-α)) :
    G r S Sᶜ - G r Sᶜ S ≤ α*(1-α) := by
  rw [twoLabs h]
  exact le_trans (sub_le_self _ (r.lossPos S)) b

omit h in
theorem area (S : Finset V) :
    4 * ((Sᶜ.card : ℝ) * S.card) ≤ (Fintype.card V : ℝ)^2 := by
  have hh : (Sᶜ.card : ℝ) + S.card = Fintype.card V := by
    exact_mod_cast Finset.card_compl_add_card S
  rw [← hh]
  nlinarith [sq_nonneg ((Sᶜ.card : ℝ) - S.card)]

/-- A directed comparison of size g forces a return path with every
    step larger than d, provided 4g > n²(d + b). b bounds probe loss. -/
theorem boundedReturn (readout : V → V → ℝ) (i j : V) (d b : ℝ) (d0 : 0 ≤ d) (b0 : 0 ≤ b)
    (bound : ∀ x y : V, D r {x} {y} ≤ readout x y+b)
    (big : (Fintype.card V : ℝ)^2*(d+b) < 4 * D r {i} {j}) :
    ReflTransGen (fun x y => d < readout x y) j i := by
  classical
  let e := fun x y : V => d < readout x y
  let T : Finset V := univ.filter (fun x => ReflTransGen e j x)
  have mem : ∀ x, x ∈ T ↔ ReflTransGen e j x := by
    intro x
    simp [T]
  by_contra no
  have hi : i ∈ Tᶜ := mem_compl.mpr (fun hx => no ((mem i).mp hx))
  have hj : j ∈ T := (mem j).mpr ReflTransGen.refl
  have cross : ∀ x ∈ T, ∀ y ∈ Tᶜ, D r {x} {y} ≤ d+b := by
    intro x hx y hy
    have lim : readout x y ≤ d := le_of_not_gt fun hxy =>
      mem_compl.mp hy ((mem y).mpr (((mem x).mp hx).tail hxy))
    exact (bound x y).trans (add_le_add_right lim _)
  have back := cut h Tᶜ i j hi (by simpa using hj)
  rw [compl_compl] at back
  have limit : D r {i} {j} ≤ ∑ _x ∈ T, ∑ _y ∈ Tᶜ, (d+b) :=
    back.trans (sum_le_sum fun x hx => sum_le_sum fun y hy => cross x hx y hy)
  simp only [sum_const, nsmul_eq_mul] at limit
  have sz := mul_le_mul_of_nonneg_right (area T) (add_nonneg d0 b0)
  nlinarith

theorem returnPath (i j : V) (d b : ℝ) (d0 : 0 ≤ d) (b0 : 0 ≤ b)
    (bound : ∀ x : V, r.loss {x} ≤ b)
    (big : (Fintype.card V : ℝ)^2*(d+b) < 4 * D r {i} {j}) :
    ReflTransGen (fun x y => d < G r {x} {y}) j i := by
  refine boundedReturn h (fun x y => G r {x} {y}) i j d b d0 b0 ?_ big
  intro x y
  unfold D
  linarith [bound x]

theorem completeReturn (i j : V) (lossless : ∀ x : V, r.loss {x}=0)
    (edge : 0 < G r {i} {j}) :
    ReflTransGen (fun x y => 0 < G r {x} {y}) j i := by
  apply returnPath h i j 0 0 le_rfl le_rfl (fun x => (lossless x).le)
  simp [D, lossless, edge]

#print axioms countPos
#print axioms mono
#print axioms coverOne
#print axioms cover
#print axioms blockLower
#print axioms blockUpper
#print axioms cut
#print axioms twoLabs
#print axioms twoLabsLoss
#print axioms area
#print axioms boundedReturn
#print axioms returnPath
#print axioms completeReturn
end ClockReturn
