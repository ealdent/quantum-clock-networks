import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic

/- A word lists the outermost factor first. The word is a hypothesis.
   The tests for disjoint witnesses require no time indices. -/
namespace StationaryHistory
open Finset

theorem exactBranches {I A : Type} [Fintype I] [Ring A]
    (R C : I → A) (x : A) (total : ∑ i, C i = 1)
    (disjoint : ∀ i j, i ≠ j → R i * R j = 0)
    (hits : ∀ i, R i * (C i * x) = C i * x) (i : I) :
    R i * x = C i * x := by
  classical
  calc
    R i * x = R i * ((∑ j, C j) * x) := by rw [total, one_mul]
    _ = ∑ j, R i * (C j * x) := by rw [sum_mul, mul_sum]
    _ = R i * (C i * x) := by
      apply sum_eq_single i
      · intro j _ hj
        calc
          _ = R i * (R j * (C j * x)) := by rw [hits]
          _ = 0 := by rw [← mul_assoc, disjoint _ _ (Ne.symm hj), zero_mul]
      · simp
    _ = _ := hits i

variable {I V : Type}

def word (E : I → V → V) (x : V) : List I → V
  | [] => x
  | i :: t => E i (word E x t)

theorem push (R : I → V → V) (F : V → V)
    (x : V) (l : List I) (h : ∀ i ∈ l, ∀ y, F (R i y) = R i (F y)) :
    F (word R x l) = word R (F x) l := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    simp only [word, h i (by simp)]
    rw [ih (fun j hj => h j (by simp [hj]))]

theorem preserved (E R : I → V → V) (sector : V → Prop)
    (stable : ∀ i x, sector x → sector (R i x))
    (singles : ∀ i x, sector x → E i x = R i x)
    (x : V) (hx : sector x) (l : List I) :
    sector (word R x l) ∧ word E x l = word R x l := by
  induction l with
  | nil => exact ⟨hx,rfl⟩
  | cons i t ih =>
    simp only [word, ih.2]
    exact ⟨stable _ _ ih.1, singles _ _ ih.1⟩

/-- If each inner reading can be replaced by a separate copy invisible to
    this particular outer test, every permutation gives the same branches. -/
theorem redundant (E R : I → V → V) (W : I → I → V → V)
    (x : V) (single : ∀ i, E i x = R i x)
    (commuteR : ∀ j k y, R j (R k y) = R k (R j y))
    (copy : ∀ i j, i ≠ j → W i j x = R j x)
    (blind : ∀ i j, i ≠ j → ∀ y, E i (W i j y) = W i j (E i y))
    (separate : ∀ i j, i ≠ j → ∀ k y, W i j (R k y) = R k (W i j y))
    (l : List I) (nd : l.Nodup) : word E x l = word R x l := by
  have replace (i : I) (t : List I) (hi : i ∉ t) :
      word (W i) x t = word R x t := by
    induction t with
    | nil => rfl
    | cons j s ih =>
      have ne : i ≠ j := fun h => hi (by simp [h])
      have hs : i ∉ s := fun h => hi (by simp [h])
      rw [word, word, ih hs]
      -- Push the outside copy through the remaining physical records.
      rw [push R (W i j) x s (fun k _ => separate i j ne k), copy i j ne]
      have eq : ∀ k ∈ s, ∀ y, R j (R k y) = R k (R j y) := by
        exact fun k _ => commuteR j k
      exact (push R (R j) x s eq).symm
  induction l with
  | nil => rfl
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp nd
    have ne : ∀ j ∈ t, i ≠ j := fun j hj h => hi (h.symm ▸ hj)
    rw [word, word, ih ht, ← replace i t hi]
    rw [push (W i) (E i) x t (fun j hj => blind i j (ne j hj)), single]
    exact (push (W i) (R i) x t (fun j hj y => (separate i j (ne j hj) i y).symm)).symm

/-- The reverse enumeration can be peeled greedily. Any already valid
    completion stays valid after deleting elements. -/
def feasible (ok : I → List I → Prop) : List I → Prop
  | [] => True
  | x :: t => ok x t ∧ feasible ok t

theorem subword {ok : I → List I → Prop}
    (weak : ∀ i s t, (∀ j ∈ s, j ∈ t) → ok i t → ok i s)
    {s t : List I} (sub : s.Sublist t) (h : feasible ok t) : feasible ok s := by
  induction sub with
  | slnil => exact h
  | cons _ _ ih => exact ih h.2
  | @cons₂ x a b sub ih =>
    exact ⟨weak _ _ _ sub.subset h.1, ih h.2⟩

theorem greedy [DecidableEq I] (ok : I → List I → Prop)
    (weak : ∀ i s t, (∀ j ∈ s, j ∈ t) → ok i t → ok i s)
    (t : List I) (i : I) (h : feasible ok t) (legal : ok i (t.erase i)) :
    feasible ok (i :: t.erase i) :=
  ⟨legal, subword weak (List.erase_sublist ..) h⟩

#print axioms exactBranches
#print axioms push
#print axioms preserved
#print axioms redundant
#print axioms subword
#print axioms greedy
end StationaryHistory
