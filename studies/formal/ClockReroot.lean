import Formal.ClockPopulation

/-!
A hidden-root ambiguity that no estimator can remove with certainty.
If the root and one child carry zero inputs the root can move across
that edge without changing a single visible input or output.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Reuse Relation

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

variable {p q : V → Bool} {t i j k : V} {x y : Word G Bool}

def inbox (G : SimpleGraph V) (t i k : V) : View G Bool k :=
  ⟨fun j => if k = t ∧ j = i ∧ G.Adj k j then some false else none,
    fun _ e => if_neg (fun z => e z.2.2)⟩

def shift (x : Word G Bool) (t i : V) : Word G Bool :=
  fun k => if k = t ∨ k = i then some (inbox G t i k,false) else x k

def crossed (t i k j : V) := (k = t ∧ j = i) ∨ (k = i ∧ j = t)

variable (v : Valid (run (parity G) p) t x) (s : sees x i t)
include v s

omit v in
theorem sees_root (k : V) : sees (shift x t i) t k ↔ k = i := by
  have g := (sees_adj s).symm
  by_cases a : k = i
  · simp [a,sees,slot,shift,inbox,g]
  simp [a,sees,slot,shift,inbox]

omit v in
theorem silent (k : V) : slot (shift x t i) i k = none := by
  have d := (sees_adj s).ne
  simp [slot,shift,inbox,d]

theorem rerouted (k j : V) : sees (shift x t i) k j ↔
    if crossed t i k j then ¬sees x k j else sees x k j := by
  have d := (sees_adj s).ne
  by_cases a : k = t
  · subst k
    rw [sees_root s]
    simp [crossed,d.symm,sees,v.empty]
  by_cases b : k = i
  · subst k
    have h : sees x i j ↔ j = t := ⟨fun e => v.single e s,by rintro rfl; exact s⟩
    have n : ¬sees (shift x t i) i j := not_not.mpr (silent s _)
    simp [h,n,crossed,d]
  simp [crossed,a,b,sees,slot,shift]

variable (u : p t = false) (w : p i = false)
include u w

omit w in
theorem root_null : sent x t = some false := by
  have on := v.honest.cites s
  have e := (untouched v on).trans u
  obtain ⟨b,r⟩ := Option.ne_none_iff_exists'.mp (mt (sent_none ..).mp on)
  rw [bit,r] at e; exact r.trans (congrArg some e)

theorem child_null : sent x i = some false := by
  have e := previous v s
  rw [w,untouched v (v.honest.cites s),u] at e
  obtain ⟨b,r⟩ := Option.ne_none_iff_exists'.mp (mt (sent_none ..).mp (sees_active s))
  rw [bit,r] at e; exact r.trans (congrArg some e)

theorem identical : sent (shift x t i) = sent x := by
  funext j
  by_cases h : j = t ∨ j = i
  · have k : sent x j = some false := by
      rcases h with rfl|rfl
      · exact root_null v s u
      exact child_null v s u w
    rw [k,sent,shift,if_pos h]; rfl
  rw [sent,sent,shift,if_neg h]

theorem alternative : Valid (run (parity G) p) i (shift x t i) := by
  have e := identical v s u w
  have same (k : V) : shift x t i k ≠ none ↔ x k ≠ none :=
    not_congr (by rw [← sent_none,e,sent_none])
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro k m b a
    rw [shift] at a
    split at a
    next d =>
      cases a
      have g : p k = false := d.elim (fun r => r ▸ u) (fun r => r ▸ w)
      simp [run,parity,g,inbox]
    exact v.honest.output _ _ _ a
  · intro k j a
    rw [e]
    by_cases r : k = t
    · subst k; rw [sees_root s] at a; subst j
      simp [child_null v s u w,slot,shift,inbox,(sees_adj s).symm]
    have b : k ≠ i := by rintro rfl; exact a (silent s _)
    have e' : shift x t i k = x k := if_neg (not_or.mpr ⟨r,b⟩)
    rw [slot_congr e']; exact v.honest.contents k j (by unfold sees at a; rwa [slot_congr e'] at a)
  · intro j k a b c
    have r := v.honest.pair j k a ((same _).mp b) ((same _).mp c)
    have g : crossed t i j k ↔ crossed t i k j := by unfold crossed; tauto
    simp only [rerouted v s,g]
    split <;> tauto
  intro k a
  rw [Rule]
  split
  next d => subst k; exact silent s
  next d =>
    by_cases h : k = t
    · subst k; exact ⟨i,(sees_root s i).mpr rfl,fun j b => (sees_root s j).mp b⟩
    have g := v.parent h ((same _).mp a)
    exact existsUnique_congr (fun j => by simp [sees,slot,shift,h,d]) |>.mp g

end ClockNetwork.Records
