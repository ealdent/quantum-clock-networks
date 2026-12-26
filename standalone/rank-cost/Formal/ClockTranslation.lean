import Formal.ClockWallHarmonic
import Formal.ClockOrderResult
import Formal.ClockGapLimit

/-!
Co-moving coordinates for a ring with only order records.
Translate the entire word, including both ends of each receipt.
The same local test and the same writing operation apply at every origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

abbrev Row (n : ℕ) [NeZero n] [Fact (2 < n)] := Tags (graph n)
abbrev rule (n : ℕ) [NeZero n] [Fact (2 < n)] := fixed (graph n)

theorem nearby (t i j : ZMod n) :
    (graph n).Adj (i+t) (j+t) ↔ (graph n).Adj i j := by
  change j+t = i+t-1 ∨ j+t = i+t+1 ↔ j = i-1 ∨ j = i+1
  rw [show i+t-1 = i-1+t by abel,show i+t+1 = i+1+t by abel,
    add_left_inj,add_left_inj]

def shift (t : ZMod n) (x : Row n) : Row n := fun i =>
  (x (i+t)).map fun r =>
    (⟨fun j => r.1.val (j+t),fun j h => r.1.property _ (mt (nearby t i j).mp h)⟩,())

variable (t : ZMod n) (x y : Row n)

theorem sleeping (i : ZMod n) : shift t x i = none ↔ x (i+t) = none := by
  simp [shift]

theorem quoted (i j : ZMod n) : slot (shift t x) i j = slot x (i+t) (j+t) := by
  unfold slot shift
  cases x (i+t) <;> rfl

theorem active (i : ZMod n) : sent (shift t x) i = sent x (i+t) := by
  unfold sent shift
  cases x (i+t) <;> rfl

theorem shift_twice : shift (-t) (shift t x) = x := by
  apply unit_word_ext
  constructor
  · intro i; simp only [ne_eq,← sent_none,active,add_assoc,neg_add_cancel,add_zero]
  intro i j; simp only [sees,quoted,add_assoc,neg_add_cancel,add_zero]

theorem starts : shift t (blank (graph n) Unit) = blank (graph n) Unit := rfl

theorem ready_shift (i : ZMod n) (h : ready x (i+t)) : ready (shift t x) i :=
  ⟨(sleeping ..).mpr h.1,fun j => (quoted t x j i).trans (h.2 _)⟩

theorem rotated_rule (u i : ZMod n) (h : Rule (u+t) x (i+t)) :
    Rule u (shift t x) i := by
  by_cases a : i = u
  · simp only [Rule,a,if_true] at h ⊢
    exact fun j => (quoted ..).trans (h _)
  simp only [Rule,if_neg (show i+t ≠ u+t from fun e => a (add_right_cancel e)),
    if_neg a] at h ⊢
  obtain ⟨j,k,d⟩ := h
  refine ⟨j-t,by simpa only [sees,quoted,sub_add_cancel] using k,?_⟩
  intro l e
  rw [eq_sub_iff_add_eq]
  apply d
  rwa [sees,quoted] at e

theorem legitimate (u : ZMod n) (h : Valid (rule n) (u+t) x) :
    Valid (rule n) u (shift t x) := by
  refine ⟨⟨fun _ _ _ _ => rfl,?_,?_⟩,fun i a =>
    rotated_rule t x u i (h.count _ (mt (sleeping t x i).mpr a))⟩
  · intro i j p
    rw [quoted,active]
    exact h.honest.contents _ _ (by rwa [sees,quoted] at p)
  intro i j z a b
  simp only [sees,quoted]
  exact h.honest.pair _ _ ((nearby ..).mpr z) (mt (sleeping ..).mpr a) (mt (sleeping ..).mpr b)

theorem writes (i : ZMod n) :
    write (rule n) (shift t x) i = shift t (write (rule n) x (i+t)) := by
  apply unit_word_ext
  constructor
  · intro j
    rw [ne_eq,ne_eq,sleeping]
    by_cases b : j = i
    · subst j; exact iff_of_true (written _ _ _) (written _ _ _)
    rw [write_ne _ _ b,write_ne _ _ (mt add_right_cancel b),sleeping]
  intro j k
  have view (z : Row n) : sees (shift t z) j k ↔ sees z (j+t) (k+t) := by
    rw [sees,quoted]; rfl
  rw [view]
  by_cases b : j = i
  · subst j
    rw [sees_write,sees_write,nearby,ne_eq,sleeping]
  rw [sees,slot_stable _ _ b,quoted,sees,slot_stable _ _ (mt add_right_cancel b)]

theorem move_back {i u : ZMod n} (k : Turn (rule n) (u+t) i x y) :
    Turn (rule n) u (i-t) (shift t x) (shift t y) := by
  refine ⟨⟨ready_shift t x _ (by rw [sub_add_cancel]; exact k.1.1),?_⟩,
    rotated_rule t y u _ (by rw [sub_add_cancel]; exact k.2)⟩
  rw [writes,sub_add_cancel,k.1.2]

theorem preserve {u : ZMod n} (h : arm (rule n) (u+t) x y) :
    arm (rule n) u (shift t x) (shift t y) := by
  simp [arm,Link] at h ⊢
  obtain ⟨i,k⟩ := h
  exact ⟨i-t,k.imp (move_back t x y) (move_back t y x)⟩

theorem translated (u : ZMod n) :
    Valid (rule n) u (shift t x) ↔ Valid (rule n) (u+t) x := by
  refine ⟨fun h => ?_,legitimate t x u⟩
  have k := legitimate (-t) (shift t x) (u+t) (by simpa using h)
  rwa [shift_twice] at k

theorem edges (u : ZMod n) :
    arm (rule n) u (shift t x) (shift t y) ↔ arm (rule n) (u+t) x y := by
  refine ⟨fun h => ?_,preserve t x y⟩
  have k := preserve (-t) (shift t x) (shift t y) (u:=u+t) (by simpa using h)
  rwa [shift_twice,shift_twice] at k

end ClockNetwork.Resonance
