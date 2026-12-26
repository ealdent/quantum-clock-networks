import Formal.ClockLatch
import Formal.ClockReceivers

/-!
On a clockwise chain the sender has no other child. Toggling both ends
of this one copy preserves the consistency of the entire history. A lone
flip at the receiving end is orthogonal to every allowed record.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]
variable {x y : Word G Bool} {t : V}

omit [DecidableEq V] in
theorem local_output (i : V) (m : View G Bool i) (b : Bool) (a : x i = some (m,b)) :
    b = run (parity G) (coin x) i m := by
  simp [run,parity,coin,bit,heard,sent,slot,a]

theorem transport (v : Sound t x)
    (on : ∀ j, y j = none ↔ x j = none)
    (arrows : ∀ j k, sees y j k ↔ sees x j k)
    (good : ∀ j k, sees x j k → slot y j k = sent y k) : Sound t y := by
  refine ⟨⟨local_output,fun j k a => good j k ((arrows ..).mp a),?_⟩,?_⟩
  · intro j k g a b
    rw [arrows,arrows]
    exact v.honest.pair _ _ g (mt (on _).mpr a) (mt (on _).mpr b)
  intro j a
  have e := v.count _ (mt (on _).mpr a)
  unfold Rule at e ⊢
  split_ifs at e ⊢
  · exact fun k => by by_contra d; exact (arrows ..).mp d (e k)
  simpa only [arrows] using e

theorem absent (i j : V) (d : ¬ sees x j i) : switch i j x = x := by
  funext k
  by_cases e : k = j
  · subst k
    simp only [switch,Function.update_self]
    by_cases u : x j = none
    · rw [u]; rfl
    obtain ⟨⟨m,b⟩,h⟩ := Option.ne_none_iff_exists'.mp u
    have r : m.val i = none := by simpa [sees,slot,h] using d
    have s : switchView i j m = m := by
      ext a
      by_cases t : a = i
      · subst a; simp [switchView,r,toggle]
      simp [switchView,t]
    simp [h,s]
  simp [switch,e]

theorem alone (i j : V) (v : Sound t x) (k : sees x j i) :
    ¬ Sound t (switch i j x) := by
  intro u
  have a := u.honest.contents j i ((switch_sees ..).mpr k)
  rw [switch_slot,if_pos ⟨rfl,rfl⟩,switch_sent,← v.honest.contents _ _ k] at a
  exact changed k a

section
variable {n : ℕ} [NeZero n] [Fact (2 < n)] {i l a : ZMod n} {z : Word (graph n) Bool}

theorem only_child (v : Sound l z) (k : priorCopy i z) (r : sees z a i) : a = i+1 := by
  rcases (sees_adj r).symm with h|h
  · subst a
    exact ((v.honest.pair i _ (Or.inl rfl) (sees_active k) (sees_active r)).mp k r).elim
  exact h

theorem paired (v : Sound l z) (k : priorCopy i z) :
    Sound l (switch i (i+1) (invert i z)) := by
  refine transport v (fun j => by simp) (fun j a => by simp) ?_
  intro j a r
  rw [switch_slot,invert_slot,switch_sent,invert_sent,v.honest.contents _ _ r]
  by_cases d : a = i
  · subst a; rw [if_pos ⟨only_child v k r,rfl⟩,if_pos rfl]
  simp [d]

end

end ClockNetwork.Fresh
