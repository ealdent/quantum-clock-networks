import Formal.ClockResidentGround
import Formal.ClockResidentCovers

/-! Two opposite optional successions. The site on the right of a
failed bond toggles in one, the site on the left in the other. This
defines permutations even on words with several failures. The given
energy law has both symmetries. It does not instruct us to use either. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset
variable {n : ℕ}

def seam (i : Fin n) := decide (i.val = 0)

def turn : Mask n ≃ Mask n where
  toFun a j := seam j ^^ a (back j)
  invFun a j := seam (ahead j) ^^ a (ahead j)
  left_inv a := by funext j; simp
  right_inv a := by funext j; simp

theorem turn_local (a : Mask n) (j : Fin n) :
    turn a j = if bad a j then !a j else a j := by
  simp only [turn,Equiv.coe_fn_mk,seam,bad]
  have aux (x y : Bool) (k : ℕ) :
      (decide (k = 0) ^^ y) = if (if k = 0 then x == y else x != y) then !x else x := by
    cases x <;> cases y <;> by_cases e : k = 0 <;> simp [e]
  exact aux _ _ _

theorem back_local (a : Mask n) (j : Fin n) :
    turn.symm a j = if bad a (ahead j) then !a j else a j := by
  simp only [turn,Equiv.coe_fn_symm_mk,seam,bad,back_ahead]
  have aux (x y : Bool) (k : ℕ) :
      (decide (k = 0) ^^ y) = if (if k = 0 then y == x else y != x) then !x else x := by
    cases x <;> cases y <;> by_cases e : k = 0 <;> simp [e]
  exact aux _ _ _

theorem turn_bad (a : Mask n) (j : Fin n) :
    bad (turn a) j = bad a (back j) := by
  simp only [turn,Equiv.coe_fn_mk,seam,bad]
  cases a (back j) <;> cases a (back (back j)) <;>
    by_cases e : j.val = 0 <;> by_cases h : (back j).val = 0 <;> simp [e,h]

def rotation : Fin n ≃ Fin n := ⟨back,ahead,ahead_back,back_ahead⟩

theorem count_turn (a : Mask n) : (faults (turn a)).card = (faults a).card := by
  simp only [faults,card_filter,turn_bad]
  exact Equiv.sum_comp rotation (fun i => if bad a i then 1 else 0)

theorem gate_turn (a : Mask n) (i : Fin n) :
    gate (turn a) i = gate a (back i) := by
  simp [gate,turn_bad]

theorem commute_link (a : Mask n) (i : Fin n) :
    link i (turn a) = turn (link (back i) a) := by
  simp only [link,gate_turn]
  split
  · funext j
    have e : back j = back i ↔ j = i := rotation.injective.eq_iff
    simp only [turn,Equiv.coe_fn_mk,StillGround.flip,e]
    split <;> simp
  · rfl

theorem on_fault (h : 2 ≤ n) (a : Mask n) (k : Fin n) (hk : faults a = {k}) :
    turn a = link k a ∧ turn.symm a = link (back k) a := by
  have hit (j : Fin n) : bad a j = true ↔ j = k := by rw [← fault,hk,mem_singleton]
  have eq (j : Fin n) : ahead j = k ↔ j = back k := by rw [eq_comm,← before_iff,eq_comm]
  constructor
  · funext j
    simp [turn_local,link,gate_iff h hk,hit,StillGround.flip]
  · funext j
    simp [back_local,link,gate_iff h hk,hit,eq,StillGround.flip]

/-- All three choices are distinct on *every* valid mask. -/
theorem alternatives (h : 2 ≤ n) (a : Mask n) (ha : Good a) :
    turn a ≠ a ∧ turn.symm a ≠ a ∧ turn a ≠ turn.symm a := by
  obtain ⟨k,hk⟩ := card_eq_one.mp ha
  have hl := on_fault h a k hk
  rw [hl.1,hl.2]
  have u (i : Fin n) : StillGround.flip i a ≠ a := by
    intro e
    have w := congrFun e i
    simp [StillGround.flip] at w
  simp only [link,gate_iff h hk,or_true,true_or,if_true,ne_eq]
  refine ⟨u _,u _,?_⟩
  intro e
  have w := congrFun e k
  simp [StillGround.flip,Ne.symm (sep h k).1] at w

end ClockNetwork.Resident.Ring
