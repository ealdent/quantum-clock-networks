import Formal.ClockSelectorRules

/-!
On string coordinates the guarded difference acts in both
directions with the same two entries. Therefore any nonzero
difference across an allowed edge has a cost, irrespective of
all other amplitudes in the vector.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y) (i : Fin m) (a : Bits m)

theorem previous_unique (j k : Fin m) (p : FollowsBit j i) (q : FollowsBit k i) : j = k :=
  Fin.ext (Nat.add_right_cancel (p.trans q.symm))

theorem next_unique (j k : Fin m) (p : FollowsBit i j) (q : FollowsBit i k) : j = k :=
  Fin.ext (p.symm.trans q)

theorem controls_act :
    (controls C i).act (string C a) = if Enabled a i then string C a else 0 := by
  rw [controls,Test.first_act,guard_string _ _ _ _ (previous_unique i)]
  split
  next p => rw [guard_string _ _ _ _ (next_unique i),Enabled,and_iff_right p]; split_ifs <;> rfl
  next p => simp [Enabled,p]

theorem controls_back :
    (controls C i).back (string C a) = if Enabled a i then string C a else 0 := by
  rw [controls,Test.first_back,guard_back,guard_back,
    guard_string _ _ _ _ (next_unique i)]
  split
  next p => rw [guard_string _ _ _ _ (previous_unique i),Enabled,and_iff_left p]; split_ifs <;> rfl
  next p => simp [Enabled,p]

theorem move_act : (move C i).act (string C a) =
    if Enabled a i then string C a - string C (toggle i a) else 0 := by
  rw [move,Test.first_act,controls_act]
  split
  · exact at_switch ..
  exact map_zero _

theorem move_back : (move C i).back (string C a) =
    if Enabled a i then string C a - string C (toggle i a) else 0 := by
  rw [move,Test.first_back]
  change (controls C i).back (onSite (difference C) i (string C a)) = _
  rw [at_switch,map_sub,controls_back,controls_back,switch_invariant]
  split <;> simp

theorem bond_component (u : ArraySpace m Y → ℂ) :
    dot (string C (before i.castSucc)) ((move C i).act u) =
      dot (string C (before i.castSucc)) u - dot (string C (before i.succ)) u := by
  rw [Test.adj,move_back,if_pos (at_start _),forward_edge,dot_sub_l]

theorem forbidden_component (j : Fin m) (h : Fault a i j) (u : ArraySpace m Y → ℂ) :
    dot (string C a) ((forbid C i j).act u) = dot (string C a) u := by
  rw [Test.adj,forbid_back,if_pos h]

end ClockNetwork.Selection
