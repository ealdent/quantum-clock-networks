import ClockFlow.MixFull
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! A signed walk uses a nonzero matrix entry in either direction.
The integer counts forward entries minus backward entries. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {U V : Local I} {i j k : I} {n m : ℤ}

inductive Walk (U : Local I) : I → I → ℤ → Prop where
  | stay (i : I) : Walk U i i 0
  | go {i j : I} : U j i ≠ 0 → Walk U i j 1
  | turn {i j : I} {n : ℤ} : Walk U i j n → Walk U j i (-n)
  | append {i j k : I} {n m : ℤ} : Walk U i j n → Walk U j k m → Walk U i k (n+m)

def joined (U : Local I) (i j : I) := ∃ n, Walk U i j n

def connected (U : Local I) := ∀ i j, joined U i j

def single (r : Reversible U) : Kit I where
  allows V := V=U
  valid _ e := e.symm ▸ r

theorem step (r : Reversible U) : Made (single r) U := .device (.inl rfl)

def tick (r : Reversible U) : Equiv.Perm (Reading (single r)) :=
  permute (step r)

def read (r : Reversible U) := label (single r)

omit [DecidableEq I] [Fintype I] in
theorem Walk.cancel (a : Walk U i k n) (b : Walk U j k n) : Walk U i j 0 := by
  simpa only [add_neg_cancel] using a.append b.turn

theorem count (r : Reversible U) (a : Walk U i j n) :
    (tick r ^ n) (read r i) = read r j := by
  induction a with
  | stay => rw [zpow_zero]; rfl
  | go x => rw [zpow_one]; exact predict (step r) x
  | turn _ h => rw [_root_.zpow_neg,← h,Equiv.Perm.inv_apply_self]
  | append _ _ h g => rw [add_comm,_root_.zpow_add,Equiv.Perm.mul_apply,h,g]

theorem zero_count (r : Reversible U) : link (single r) i j ↔ Walk U i j 0 := by
  constructor
  · intro h
    induction h with
    | refl => exact .stay _
    | symm _ b => simpa using b.turn
    | trans _ _ b c => simpa using b.append c
    | @move i j a b V d _ x y w =>
      rcases d with u|u
      · change V=U at u
        subst V
        simpa using ((Walk.go x).turn.append w).append (.go y)
      change Vᴴ=U at u
      have p : U i a ≠ 0 := by rw [← u]; simpa using x
      have q : U j b ≠ 0 := by rw [← u]; simpa using y
      simpa using ((Walk.go p).append w).append (Walk.go q).turn
  intro a
  exact same.mp (by simpa only [zpow_zero,Equiv.Perm.one_apply,read] using count r a)

end ClockFlow.Mixing
