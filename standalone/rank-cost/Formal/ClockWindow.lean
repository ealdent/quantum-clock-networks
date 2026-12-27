import Formal.ClockCircle

/-!
Put the particle at t. A possible nonempty pattern consists of the
particle site and two arms, separated by the dormant interval (a,b].
Here 0 ≤ a < b < n. We first construct each such word directly and
check all register constraints, without using an activation schedule.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Circle
open Token

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

abbrev Gap (n : ℕ) := (b : Fin n) × Fin b.val

def lo (g : Gap n) := g.2.val
def hi (g : Gap n) := g.1.val

omit [NeZero n] [Fact (2 < n)] in
theorem margins (g : Gap n) : lo g < hi g ∧ hi g < n := ⟨g.2.isLt,g.1.isLt⟩

def openAt (t : ZMod n) (g : Gap n) (i : ZMod n) : Prop :=
  pos t i ≤ lo g ∨ hi g < pos t i

def arrow (t : ZMod n) (g : Gap n) (i j : ZMod n) : Prop :=
  (j = i-1 ∧ 0 < pos t i ∧ pos t i ≤ lo g) ∨ (j = i+1 ∧ hi g < pos t i)

variable {i j t : ZMod n} {g : Gap n}

theorem adjacent (a : arrow t g i j) : (graph n).Adj i j := a.imp And.left And.left

omit [NeZero n] [Fact (2 < n)] in
theorem arrow_on (a : arrow t g i j) : openAt t g i :=
  a.imp (fun h => h.2.2) And.right

theorem arrow_parent (a : arrow t g i j) : openAt t g j := by
  rcases a with ⟨rfl,p,m⟩|⟨rfl,p⟩
  · have z := pred_step (i := i) (t := t) (by rintro rfl; rw [here] at p; omega)
    left; omega
  rcases forward t i with z|⟨_,z⟩
  · right; omega
  left; omega

def incoming (t : ZMod n) (g : Gap n) (i : ZMod n) : View (graph n) Unit i :=
  ⟨fun j => if arrow t g i j then some () else none,fun _ h => if_neg fun k => h (adjacent k)⟩

def word (t : ZMod n) (g : Gap n) : Tags (graph n) :=
  fun i => if openAt t g i then some (incoming t g i,()) else none

theorem word_active (t : ZMod n) (g : Gap n) (i : ZMod n) :
    word t g i ≠ none ↔ openAt t g i := by simp [word]

theorem word_sees (t : ZMod n) (g : Gap n) (i j : ZMod n) :
    sees (word t g) i j ↔ arrow t g i j := by
  by_cases h : openAt t g i
  · simp [sees,slot,word,h,incoming]
  simp [sees,slot,word,h,mt arrow_on h]

omit [NeZero n] in
theorem arrow_next (t : ZMod n) (g : Gap n) (i : ZMod n) :
    arrow t g i (i+1) ↔ hi g < pos t i := by simp [arrow,(diff i).symm]

omit [NeZero n] in
theorem arrow_prev (t : ZMod n) (g : Gap n) (i : ZMod n) :
    arrow t g i (i-1) ↔ 0 < pos t i ∧ pos t i ≤ lo g := by simp [arrow,diff]

theorem arrow_pair_next (a : openAt t g i) (b : openAt t g (i+1)) :
    arrow t g i (i+1) ↔ ¬arrow t g (i+1) i := by
  have r := arrow_prev t g (i+1)
  rw [add_sub_cancel_right] at r
  rw [arrow_next,r]
  unfold openAt at a b
  have m := margins g
  rcases forward t i with p|p <;> omega

theorem arrow_pair (a : openAt t g i) (b : openAt t g j) (e : (graph n).Adj i j) :
    arrow t g i j ↔ ¬arrow t g j i := by
  rcases e with rfl|rfl
  · have prev := arrow_pair_next b (by rw [sub_add_cancel]; exact a)
    rw [sub_add_cancel] at prev
    exact not_not.symm.trans prev.not.symm
  exact arrow_pair_next a b

theorem word_valid (t : ZMod n) (g : Gap n) : Valid (fixed (graph n)) t (word t g) := by
  refine ⟨⟨fun _ _ _ _ => Subsingleton.elim _ _,?_,?_⟩,?_⟩
  · intro i j h
    have v := arrow_parent ((word_sees ..).mp h)
    have r := (sent_none (word t g) j).not.mpr ((word_active ..).mpr v)
    obtain ⟨u,a⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨z,b⟩ := Option.ne_none_iff_exists'.mp r
    rw [a,b]
  · intro i j e a b
    rw [word_sees,word_sees]
    exact arrow_pair ((word_active ..).mp a) ((word_active ..).mp b) e
  intro i on
  have a := (word_active ..).mp on
  have m := margins g
  by_cases n : i = t
  · subst i
    rw [Rule,if_pos rfl]
    intro j
    by_contra e
    have c := (word_sees ..).mp e
    unfold arrow at c; rw [here] at c; omega
  rw [Rule,if_neg n]
  have p := pos_positive (Ne.symm n)
  simp only [word_sees,arrow]
  rcases a with h|h
  · exact ⟨i-1,Or.inl ⟨rfl,p,h⟩,fun j w => (w.resolve_right fun b => by omega).1⟩
  exact ⟨i+1,Or.inr ⟨rfl,h⟩,fun j w => (w.resolve_left fun b => by omega).1⟩

def choose (t : ZMod n) : Option (Gap n) → Pattern (graph n)
  | none => ⟨(t,_),valid_blank _ t⟩
  | some g => ⟨(t,_),word_valid t g⟩

end ClockNetwork.Circle
