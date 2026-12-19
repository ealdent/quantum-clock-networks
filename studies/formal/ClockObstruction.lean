import Formal.ClockProbe

/-!
Two small histories obstruct single-shot recovery. Both possible
orders fit the same settings and the same complete output vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Reuse Relation

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

variable {i j k : V} {p : V → Bool}

theorem double (f : Policy G Bool) (h : G.Adj i j) :
    ∃ x, Valid f i x ∧ sees x j i ∧ ∀ u, x u ≠ none ↔ u = i ∨ u = j := by
  let a := write f (blank G Bool) i
  have e : Valid f i a := by
    refine (valid_blank f i).up (i:=i) ⟨⟨ready_blank ..,rfl⟩,?_⟩
    rw [Rule,if_pos rfl]
    intro k; simp [a,slot_write,sent,blank]
  have on (u) : a u ≠ none ↔ u = i := by
    by_cases m : u = i
    · subst u; exact iff_of_true (written _ _ _) rfl
    rw [show a u = none from write_ne _ _ m]; simp [m]
  have s (u) : sees (write f a j) j u ↔ u = i := by
    rw [sees_write,on,and_iff_right_of_imp]
    rintro rfl; exact h.symm
  have r := e.honest.dormant (not_not.mp (mt (on j).mp h.ne.symm))
  refine ⟨write f a j,e.up (i:=j) ⟨⟨r,rfl⟩,?_⟩,(s i).mpr rfl,?_⟩
  · rw [Rule,if_neg h.ne.symm]
    exact ⟨_,(s i).mpr rfl,fun _ => (s _).mp⟩
  intro u
  by_cases k : u = j
  · subst u; exact iff_of_true (written _ _ _) (Or.inr rfl)
  rw [write_ne _ _ k,on,or_iff_left k]

theorem triple (f : Policy G Bool) (a : G.Adj i j) (b : G.Adj j k)
    (d : i ≠ k) (c : ¬G.Adj i k) :
    ∃ x, Valid f i x ∧ sees x j i ∧ sees x k j ∧ ∀ u, x u ≠ none ↔ u = i ∨ u = j ∨ u = k := by
  obtain ⟨x,e,s,on⟩ := double f a
  have r := e.honest.dormant (not_not.mp (mt (on k).mp (not_or.mpr ⟨d.symm,b.ne.symm⟩)))
  have one (u) : sees (write f x k) k u ↔ u = j := by
    rw [sees_write,on]
    constructor
    · rintro ⟨g,rfl|h⟩
      · exact (c g.symm).elim
      exact h
    rintro rfl; exact ⟨b.symm,Or.inr rfl⟩
  refine ⟨write f x k,e.up (i:=k) ⟨⟨r,rfl⟩,?_⟩,?_,(one _).mpr rfl,?_⟩
  · rw [Rule,if_neg d.symm]
    exact ⟨_,(one j).mpr rfl,fun _ => (one _).mp⟩
  · rwa [sees,slot_stable _ _ b.ne]
  intro u
  by_cases z : u = k
  · subst u; exact iff_of_true (written _ _ _) (Or.inr (Or.inr rfl))
  rw [write_ne _ _ z,on,or_iff_left z]

omit [DecidableEq V] in
theorem sent_bit {x : Word G Bool} (on : x i ≠ none) : sent x i = some (bit x i) := by
  obtain ⟨_,e⟩ := Option.ne_none_iff_exists'.mp (mt (sent_none ..).mp on)
  rw [bit,e]; rfl

theorem ones (a : G.Adj i j) (b : G.Adj j k) (d : i ≠ k) (c : ¬G.Adj i k)
    (u : p i = true) (v : p j = true) (w : p k = true) :
    ∃ x, Valid (run (parity G) p) i x ∧ sees x j i ∧ sees x k j ∧
      ∀ l, sent x l = if l = j then some false else if l = i ∨ l = k then some true else none := by
  obtain ⟨x,e,s,t,on⟩ := triple (run (parity G) p) a b d c
  have r := e.honest.cites s
  have h : bit x i = true := (untouched e r).trans u
  have q : bit x j = false := by rw [previous e s,h,v]; rfl
  have f : bit x k = true := by rw [previous e t,w,q]; rfl
  refine ⟨x,e,s,t,?_⟩
  intro l
  split
  next m => subst l; rw [sent_bit (sees_active s),q]
  split
  next m =>
    rcases m with rfl|rfl
    · rw [sent_bit r,h]
    rw [sent_bit (sees_active t),f]
  rw [sent_none]; exact not_not.mp (mt (on l).mp (by tauto))

end ClockNetwork.Records
