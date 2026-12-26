import Formal.ClockEncoding

/-!
Local register consistency is weaker than global consistency. The tests
in this file inspect one occupied site, or the two endpoints of an edge.
The pair test demands exactly one receipt on each occupied edge.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

structure Honest (f : Policy G B) (x : Word G B) : Prop where
  output : ∀ i m b, x i = some (m,b) → b = f i m
  contents : ∀ i j, sees x i j → slot x i j = sent x j
  pair : ∀ i j, G.Adj i j → x i ≠ none → x j ≠ none → (sees x i j ↔ ¬sees x j i)

variable {f : Policy G B} {x y : Word G B} {i j : V}

omit [DecidableEq V] in
theorem Honest.cites (a : Honest f x) (h : sees x i j) : x j ≠ none :=
  fun e => h ((a.contents _ _ h).trans ((sent_none x j).mpr e))

omit [DecidableEq V] in
theorem Honest.dormant (a : Honest f x) (e : x i = none) : ready x i :=
  ⟨e,fun _ => by by_contra n; exact a.cites n e⟩

omit [DecidableEq V] in
theorem honest_blank (f : Policy G B) : Honest f (blank G B) := by
  refine ⟨fun _ _ _ h => ?_,fun _ _ h => ?_,fun _ _ _ h => ?_⟩
  · cases h
  · exact (h rfl).elim
  exact (h rfl).elim

theorem Honest.write {k : V} (h : Honest f x) (r : ready x k) : Honest f (write f x k) := by
  refine ⟨?_,?_,?_⟩
  · intro i m b e
    by_cases n : i = k
    · subst i; rw [write_self] at e; cases e; rfl
    rw [write_ne _ _ n] at e; exact h.output _ _ _ e
  · intro i j saw
    have ne : j ≠ k := by rintro rfl; exact saw (write_unseen f r i)
    have eq : sent (ClockNetwork.write f x k) j = sent x j := by
      simp only [sent,write_ne _ _ ne]
    by_cases n : i = k
    · subst i
      rw [eq,slot_write,if_pos (sees_adj saw)]
    rw [slot_stable _ _ n,eq]
    exact h.contents _ _ (by unfold sees at saw; rwa [slot_stable _ _ n] at saw)
  intro i j edge ai aj
  by_cases u : i = k
  · subst i; rw [write_ne _ _ edge.ne.symm] at aj
    exact iff_of_true ((sees_write _ _ _ _).mpr ⟨edge,aj⟩)
      (fun t => t (write_unseen f r _))
  rw [write_ne _ _ u] at ai
  by_cases v : j = k
  · subst j
    exact iff_of_false (fun t => t (write_unseen f r _))
      (fun g => g ((sees_write _ _ _ _).mpr ⟨edge.symm,ai⟩))
  rw [write_ne _ _ v] at aj
  unfold sees; rw [slot_stable _ _ u,slot_stable _ _ v]; exact h.pair _ _ edge ai aj

theorem Grow.honest {D : Finset V} (p : Grow f D (blank G B) x) : Honest f x := by
  induction p with
  | start => exact honest_blank f
  | add _ _ a ih => exact ih.write a

theorem Honest.clear {k : V} (a : Honest f x) (last : ∀ i, slot x i k = none) :
    Honest f (clear x k) := by
  refine ⟨?_,?_,?_⟩
  · intro i m b e
    by_cases n : i = k
    · subst i; rw [clear_self] at e; cases e
    rw [clear_ne _ n] at e
    exact a.output _ _ _ e
  · intro i j e
    have n : i ≠ k := by rintro rfl; exact sees_active e (clear_self ..)
    unfold sees at e
    rw [slot_congr (clear_ne x n)] at e ⊢
    have v : j ≠ k := by rintro rfl; exact e (last i)
    rw [a.contents _ _ e]; simp only [sent,clear_ne _ v]
  intro i j edge hi hj
  have u : i ≠ k := by rintro rfl; exact hi (clear_self ..)
  have v : j ≠ k := by rintro rfl; exact hj (clear_self ..)
  rw [clear_ne _ u] at hi
  rw [clear_ne _ v] at hj
  unfold sees; rw [slot_congr (clear_ne x u),slot_congr (clear_ne x v)]
  exact a.pair _ _ edge hi hj

theorem Honest.remove (a : Honest f x) (on : x i ≠ none) (last : ∀ j, slot x j i = none) :
    Move f i (ClockNetwork.clear x i) x := by
  refine ⟨(a.clear last).dormant (clear_self ..),?_⟩
  funext j
  by_cases e : j = i
  · subst j
    obtain ⟨⟨m,b⟩,t⟩ := Option.ne_none_iff_exists'.mp on
    have h : listen (ClockNetwork.clear x i) i = m := by
      apply Subtype.ext
      funext k
      have mk : slot x i k = m.val k := by rw [slot,t]; rfl
      rw [← mk]
      by_cases d : G.Adj i k
      · have eq : sent (ClockNetwork.clear x i) k = sent x k := by
          simp [sent,clear_ne _ d.ne.symm]
        change (if G.Adj i k then _ else _) = _
        rw [if_pos d,eq]
        by_cases n : x k = none
        · rw [(sent_none x k).mpr n]
          by_contra bad
          exact a.cites (Ne.symm bad : slot x i k ≠ none) n
        exact (a.contents _ _ ((a.pair _ _ d on n).mpr (fun q => q (last k)))).symm
      simp [listen,d,mk,m.property _ d]
    rw [write_self,h,t,a.output _ _ _ t]
  rw [write_ne _ _ e,clear_ne _ e]

end ClockNetwork
