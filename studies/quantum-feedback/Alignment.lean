import Std
/-! A convex score on the incident directions at each vertex. The discrete
slopes of that score are allowed to be different at different vertices.
A single-edge optimum forces a strict ranking along every edge. -/
namespace Alignment
open Lean.Grind Std

variable {V : Type}

def Walk (R : V → V → Prop) : V → V → Prop :=
  Relation.TransGen R

theorem triangle_count : ∀ a b c : Bool,
    (if a && !c then 1 else 0 : Nat) + (if b && !a then 1 else 0) +
      (if c && !b then 1 else 0) + (if a == b && b == c then 1 else 0) = 1 := by
  decide +kernel

theorem strict_edge (R : V → V → Prop) (d : V → Nat) (u : V → Nat → Int)
    (room : ∀ i j, R i j → 0 < d i)
    (convex : ∀ i k, u i (k+1) - u i k < u i (k+2) - u i (k+1))
    (stable : ∀ i j, R i j →
      u i (d i - 1) + u j (d j + 1) ≤ u i (d i) + u j (d j))
    {i j : V} (h : R i j) :
    u j (d j + 1) - u j (d j) < u i (d i + 1) - u i (d i) := by
  have hh := room i j h
  have s := stable i j h
  have k := convex i (d i - 1)
  rw [show d i - 1 + 1 = d i by omega, show d i - 1 + 2 = d i + 1 by omega] at k
  omega

theorem walk_decreases (R : V → V → Prop) (w : V → Int)
    (dec : ∀ i j, R i j → w j < w i) {i j : V} (h : Walk R i j) : w j < w i := by
  unfold Walk at h
  induction h with
  | single e => exact dec _ _ e
  | tail h e ih => exact Int.lt_trans (dec _ _ e) ih

theorem acyclic (R : V → V → Prop) (d : V → Nat) (u : V → Nat → Int)
    (room : ∀ i j, R i j → 0 < d i)
    (convex : ∀ i k, u i (k+1) - u i k < u i (k+2) - u i (k+1))
    (stable : ∀ i j, R i j →
      u i (d i - 1) + u j (d j + 1) ≤ u i (d i) + u j (d j)) (i : V) : ¬Walk R i i := by
  intro p
  have a := walk_decreases R (fun j => u j (d j + 1) - u j (d j))
    (fun _ _ h => strict_edge R d u room convex stable h) p
  exact Int.lt_irrefl _ a

theorem swap_degrees (a b : Nat) (adj : a=b+1) :
    a-1=b ∧ b+1=a ∧ (a*a+b*b=(a-1)*(a-1)+(b+1)*(b+1)) := by
  rw [show a-1=b by omega, ← adj]
  simp [Nat.add_comm]

variable {F : Type} [Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
theorem variance_bound (var within between reset flip cap inv : F)
    (split : var=within+between) (base : within ≤ reset)
    (second : between ≤ inv*(cap*reset+cap*flip))
    (nn : 0 ≤ flip) : var ≤ (1+inv*cap)*(reset+flip) := by grind

theorem point_cost (x p k : F) (pk : x=p*k)
    (hk : 1 ≤ k) (hp : 0 ≤ p) : x + p ≤ 2*x := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hk hp
  grind

#print axioms triangle_count
#print axioms strict_edge
#print axioms walk_decreases
#print axioms acyclic
#print axioms swap_degrees
#print axioms variance_bound
#print axioms point_cost
end Alignment
