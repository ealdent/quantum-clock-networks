import Formal.RingStation

/-!
If no connected cover exists, three (possibly repeated) sensing edges
witness it. Each site is assigned one edge it cannot see. Assignments
agree across every assisting link. We use the cut definition of
connectedness directly, so this also works for loops and parallel pairs.
-/
noncomputable section
namespace RingMissing
open RingGraph Finset

abbrev Three := Fin 3
variable {E L : Type} [Fintype E] [DecidableEq E] {R : RingHaar.Ring E} {X : Links E L}

def ClosedUnder (X : Links E L) (C : Finset E) :=
  ∀ k, (X k).1 ∈ C ↔ (X k).2 ∈ C

def component (X : Links E L) (a : E) : Finset E := by
  classical
  exact univ.filter (fun i => ∀ W, ClosedUnder X W → (a ∈ W ↔ i ∈ W))

theorem mem (a i : E) : i ∈ component X a ↔ ∀ W, ClosedUnder X W → (a ∈ W ↔ i ∈ W) := by
  classical
  simp [component]

theorem own (X : Links E L) (a : E) : a ∈ component X a :=
  (mem _ _).mpr fun _ _ => Iff.rfl

theorem closed (X : Links E L) (a : E) : ClosedUnder X (component X a) := by
  intro k
  rw [mem,mem]
  exact ⟨fun h W d => (h W d).trans (d k),fun h W d => (h W d).trans (d k).symm⟩

omit [Fintype E] [DecidableEq E] in
theorem carry {C : Finset E} (cl : ClosedUnder X C) {u v : E} {k : L}
    (e : across X k u v) (h : u ∈ C) : v ∈ C := by
  have q := cl k
  rcases e with e|e <;> rw [e] at q
  · exact q.mp h
  · exact q.mpr h

theorem connected (X : Links E L) (a : E) : Connected X (component X a) := by
  intro W ne sub diff
  by_contra fail
  have step {i j : E} {l : L} (h : i ∈ W) (e : across X l i j) : j ∈ W := by
    by_contra d
    exact fail ⟨i,h,j,carry (closed X a) e (sub h),d,l,e⟩
  have cl : ClosedUnder X W := fun k =>
    ⟨fun h => step (l := k) h (Or.inl rfl),fun h => step (l := k) h (Or.inr rfl)⟩
  obtain ⟨i,hi⟩ := ne
  have ha := (mem a i |>.mp (sub hi) W cl).mpr hi
  exact diff (Subset.antisymm sub (fun j hj => ((mem a j).mp hj W cl).mp ha))

structure Blind (R : RingHaar.Ring E) (X : Links E L) (p : Three → E) (g : E → Three) : Prop where
  same : ∀ k, g (X k).1 = g (X k).2
  absent : ∀ i, i ≠ p (g i) ∧ R.next.symm i ≠ p (g i)

theorem witness [Nonempty E] (none : ¬ ∃ C, Covers R C ∧ Connected X C) :
    ∃ p g, Blind R X p g := by
  have misses (a : E) : ∃ i, i ∉ component X a ∧ R.next i ∉ component X a := by
    by_contra! h
    exact none ⟨component X a,fun i => or_iff_not_imp_left.mpr (h i),connected X a⟩
  let i := Classical.arbitrary E
  obtain ⟨j,hj,hj'⟩ := misses i
  obtain ⟨k,hk,hk'⟩ := misses (R.next i)
  let g (q : E) : Three := if q ∈ component X i then 1 else
    if q ∈ component X (R.next i) then 2 else 0
  refine ⟨![i,j,k],g,?_,?_⟩
  · intro l
    simp only [g,closed X i l,closed X (R.next i) l]
  · intro q
    by_cases h : q ∈ component X i
    · simp only [g,h,if_true]
      change q ≠ j ∧ R.next.symm q ≠ j
      rw [Ne,Ne,R.next.symm_apply_eq]
      exact ⟨fun e => hj (e ▸ h),fun e => hj' (e ▸ h)⟩
    by_cases d : q ∈ component X (R.next i)
    · simp only [g,h,if_false,d,if_true]
      change q ≠ k ∧ R.next.symm q ≠ k
      rw [Ne,Ne,R.next.symm_apply_eq]
      exact ⟨fun e => hk (e ▸ d),fun e => hk' (e ▸ d)⟩
    · simp only [g,h,if_false,d]
      change q ≠ i ∧ R.next.symm q ≠ i
      rw [Ne,Ne,R.next.symm_apply_eq]
      exact ⟨fun e => h (e.symm ▸ own X i),fun e => d (e.symm ▸ own X (R.next i))⟩

end RingMissing
