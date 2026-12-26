import Formal.ClockTokenLaw

/-!
Reuse convention. A laboratory may operate jointly on the messages of
all trials. Each port transmits only its own trial's bit or symbol.
Absent arrows are flagged by none. For every fixed set of diagrams we
count all solutions of the simultaneous equations with weight one.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reuse

variable {V T B : Type}

abbrev Wires (V T : Type) := T → V → V → Prop
abbrev Control (V T B : Type) := V → (T → V → Option B) → T → B

def edge (r : Wires V T) (i j : V) : Prop := ∃ t, r t i j

def input (r : Wires V T) (x : V → T → B) (j : V) (t : T) (i : V) :=
  if r t i j then some (x i t) else none

def obeys (r : Wires V T) (F : Control V T B) (x : V → T → B) :=
  ∀ j, x j = F j (input r x j)

variable {r : Wires V T}

theorem unique (w : WellFounded (edge r)) (F : Control V T B) :
    ∃! x, obeys r F x := by
  let alg (j : V) (prev : ∀ i, edge r i j → T → B) : T → B :=
    F j fun t i => if h : r t i j then some (prev i ⟨t,h⟩ t) else none
  let x : V → T → B := w.fix alg
  have good : obeys r F x := by
    intro j
    change w.fix alg j = _
    rw [WellFounded.fix_eq]
    rfl
  refine ⟨x,good,fun y hy => ?_⟩
  funext j
  induction j using w.induction with
  | h j ih =>
    rw [good j,hy j]
    congr 1
    funext t i
    by_cases e : r t i j
    · simp only [input,if_pos e,ih i ⟨t,e⟩]
    simp [input,e]

def broadcast (V T : Type) : Control V T Bool :=
  fun _ m _ => decide (∃ t i, m t i = some true)

def possible (r : Wires V T) (j : V) (_ : T) := decide (¬Acc (edge r) j)

theorem on_iff (x : V → T → Bool) (j : V) (b : T) :
    broadcast V T j (input r x j) b = true ↔ ∃ t i, r t i j ∧ x i t = true := by
  simp [broadcast,input,ite_eq_iff]

theorem all_dark (r : Wires V T) : obeys r (broadcast V T) (fun _ _ => false) := by
  intro j; funext t
  symm
  rw [Bool.eq_false_iff,Ne,on_iff]
  simp

theorem extra (r : Wires V T) : obeys r (broadcast V T) (possible r) := by
  intro j; funext b
  apply Bool.eq_iff_iff.mpr
  rw [on_iff,possible,decide_eq_true_eq]
  constructor
  · intro n
    by_contra e
    apply n
    exact Acc.intro j fun i q => by
      obtain ⟨t,h⟩ := q
      by_contra z
      exact e ⟨t,i,h,decide_eq_true z⟩
  rintro ⟨t,i,h,p⟩ a
  exact (of_decide_eq_true p) (a.inv ⟨t,h⟩)

theorem one_test :
    (∃! x, obeys r (broadcast V T) x) ↔ WellFounded (edge r) := by
  refine ⟨fun w => ?_,fun w => unique w _⟩
  have e := w.unique (all_dark r) (extra r)
  refine ⟨fun j => Acc.intro j fun i h => ?_⟩
  obtain ⟨t,_⟩ := h
  by_contra n
  exact Bool.false_ne_true ((congrFun (congrFun e i) t).trans (decide_eq_true n))

theorem criterion : (∀ (B : Type) (F : Control V T B), ∃! x, obeys r F x) ↔
    WellFounded (edge r) :=
  ⟨fun h => one_test.mp (h _ _),fun w _ F => unique w F⟩

open Relation

theorem no_return (w : WellFounded (edge r)) (i : V) : ¬TransGen (edge r) i i := by
  induction i using w.transGen.induction with
  | h i ih => exact fun e => ih i e e

theorem impossible {i j : V} (a : TransGen (edge r) i j) (b : TransGen (edge r) j i) :
    ¬ WellFounded (edge r) := fun w => no_return w i (a.trans b)

end ClockNetwork.Reuse
