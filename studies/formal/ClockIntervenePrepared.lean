import Formal.ClockInterveneBlocks

/-! Realize every admissible pair of quadratures by positive states.
Use fair single outputs throughout the constructions. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

variable {X : Type} [DecidableEq X]

theorem built_entries {p q r t : X} (a : p ≠ q) (b : p ≠ r) (c : p ≠ t)
    (d : q ≠ r) (e : q ≠ t) (f : r ≠ t) (z w : ℂ) :
    build p q r t z w p q = z ∧ build p q r t z w r t = w := by
  simp [build,block,diagAt,offsetAt,a,b,c,d,e,f,a.symm,b.symm,c.symm,d.symm,e.symm,f.symm]

theorem built_support {p q r t i j : X} {z w : ℂ}
    (h : build p q r t z w i j ≠ 0) :
    i = j ∨ (z ≠ 0 ∧ ((i = p ∧ j = q) ∨ (i = q ∧ j = p))) ∨
           (w ≠ 0 ∧ ((i = r ∧ j = t) ∨ (i = t ∧ j = r))) := by
  by_contra! bad
  obtain ⟨ne,a,b⟩ := bad
  have u (x : X) : diagAt x i j = 0 := if_neg (by grind)
  have g (x y : X) (k : ℂ)
      (m : k ≠ 0 → ¬ ((i = x ∧ j = y) ∨ (i = y ∧ j = x))) :
      block x y k i j = 0 := by
    by_cases e : k = 0
    · simp [block,e]
    simp [block,u,offsetAt,(not_or.mp (m e)).1,(not_or.mp (m e)).2]
  exact h (by simp [build,u,g p q z (by grind),g r t w (by grind)])

def source2 (z w : ℂ) : Table Pair := build low high up down z w

theorem source_state {z w : ℂ} (h : diamond z w) : State (source2 z w) :=
  build_state (by decide) (by decide) h

theorem source_balanced (z w : ℂ) (r : Table Pair) :
    Balanced (tensor (source2 z w) r) := by
  intro i j e
  have h := built_support (p := low) (q := high) (r := up) (t := down)
    (z := z) (w := w) (i := i.1) (j := j.1) (left_ne_zero_of_mul e)
  rcases h with k | ⟨-,⟨a,b⟩|⟨a,b⟩⟩ | ⟨-,⟨a,b⟩|⟨a,b⟩⟩
  · simp [k]
  all_goals simp [a,b,low,high,up,down]

theorem source_fixed (w : ℂ) : Invariant energy (source2 0 w) := by
  intro i j k
  by_contra m
  have h := built_support (p := low) (q := high) (r := up) (t := down)
    (z := 0) (w := w) (i := i) (j := j) m
  rcases h with rfl | ⟨e,-⟩ | ⟨-,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    norm_num [energy,sumLaw,up,down,charge] at *

def correlated (z w : ℂ) :=
  build (slot low) (slot high) (slot up) (slot down) z w

theorem joint_example {z w : ℂ} (h : diamond z w) :
    State (correlated z w) ∧ Invariant whole (correlated z w) ∧
    Balanced (correlated z w) ∧ signal (correlated z w) low = z ∧
    signal (correlated z w) up = w := by
  have r (i j : Box) (m : correlated z w i j ≠ 0) :=
    built_support (p := slot low) (q := slot high) (r := slot up) (t := slot down)
      (i := i) (j := j) (z := z) (w := w) m
  refine ⟨build_state (by decide) (by decide) h,?_,?_,?_⟩
  · intro i j k
    by_contra m
    rcases r i j m with rfl|⟨-,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨-,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      norm_num [whole,energy,sumLaw,charge,slot,flip,low,high,up,down] at k
  · intro i j e
    rcases r i j e with rfl|⟨-,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨-,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
      simp [slot,low,high,up,down]
  exact built_entries (p := slot low) (q := slot high) (r := slot up) (t := slot down)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _

end ClockNetwork.Intervene.PairTest
