import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The selector is held fixed except for its sign. Work pointwise over
   all choices of the cell, the two addresses, and the inert dial label.
   Bits name signs. Equality of a parity means equality of a sign product. -/
namespace Selector
variable {I : Type} [DecidableEq I]

structure Site (I : Type) where
  a : I
  b : I
  member : I → Bool

structure State (I : Type) where
  z : I → Bool
  u : I → Bool
  v : I → Bool
  t : Bool

def active (s : Site I) (i : I) : Bool :=
  decide (s.a = i) && !(s.member s.a)

def lamp (s : Site I) (i j : I) : Bool :=
  active s i && s.member s.b && decide (s.b = j)

def flip (s : Site I) (i : I) (y : State I) : State I :=
  ⟨fun j => xor (y.z j) (decide (j = i)),
   fun j => xor (y.u j) (decide (j = i)),
   fun j => xor (y.v j) (lamp s i j),
   xor y.t (active s i)⟩

private theorem exch (a b c : Bool) : xor (xor a b) c = xor (xor a c) b := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem parity (a b c : Bool) : xor (xor a c) (xor b c) = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem involution (s : Site I) (i : I) (y : State I) :
    flip s i (flip s i y) = y := by
  simp [flip]

theorem switches_commute (s : Site I) (i j : I) (y : State I) :
    flip s i (flip s j y) = flip s j (flip s i y) := by
  unfold flip
  dsimp only
  congr 1
  · funext k; exact exch _ _ _
  · funext k; exact exch _ _ _
  · funext k; exact exch _ _ _
  · exact exch _ _ _

theorem setting (s : Site I) (i : I) (y : State I) :
    (flip s i y).z i = !(y.z i) := by
  simp [flip]

theorem other_setting (s : Site I) (i j : I) (y : State I) (h : j ≠ i) :
    (flip s i y).z j = y.z j := by
  simp [flip,h]

theorem pin (s : Site I) (i j : I) (y : State I) :
    xor ((flip s i y).z j) ((flip s i y).u j) = xor (y.z j) (y.u j) :=
  parity _ _ _

theorem first_factor (s : Site I) (i : I) (y : State I)
    (h : s.member s.a = false) :
    xor (flip s i y).t ((flip s i y).u s.a) = xor y.t (y.u s.a) := by
  simp only [flip, active, h, Bool.not_false, Bool.and_true]
  exact parity _ _ _

theorem second_factor (s : Site I) (i : I) (y : State I)
    (h : s.member s.b = true) :
    xor (flip s i y).t ((flip s i y).v s.b) = xor y.t (y.v s.b) := by
  simp only [flip, lamp, h, decide_true, Bool.and_true]
  exact parity _ _ _

theorem lamp_iff (s : Site I) (i j : I) (y : State I) :
    (flip s i y).v j ≠ y.v j ↔
      s.a = i ∧ s.b = j ∧ s.member i = false ∧ s.member j = true := by
  have h : ∀ a b : Bool, xor a b ≠ a ↔ b = true := by
    intros a b; cases a <;> cases b <;> decide
  simp only [flip,h,lamp,active,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨rfl,hi⟩,hj⟩,rfl⟩
    exact ⟨rfl,rfl,hi,hj⟩
  · rintro ⟨rfl,rfl,hi,hj⟩
    exact ⟨⟨⟨rfl,hi⟩,hj⟩,rfl⟩

theorem fixed_report (s : Site I) (i j : I) (y : State I)
    (h : s.member j = true → s.member i = true) :
    (flip s i y).v j = y.v j := by
  by_contra ne
  obtain ⟨_,_,hi,hj⟩ := (lamp_iff s i j y).mp ne
  simp [h hj] at hi

#print axioms involution
#print axioms switches_commute
#print axioms setting
#print axioms other_setting
#print axioms pin
#print axioms first_factor
#print axioms second_factor
#print axioms lamp_iff
#print axioms fixed_report
end Selector

namespace HiddenPurity
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The off-diagonal sum in the collision probability drops by four
    times the positive incident weight on flipping one sign. -/
theorem change (g : I → I → ℝ) (i : I)
    (sym : ∀ j, g j i = g i j) (diag : g i i = 0) :
    (∑ j, ∑ k, g j k) -
    (∑ j, ∑ k, g j k * (1-2*(if j=i then 1 else 0)) * (1-2*(if k=i then 1 else 0))) =
    4 * ∑ j, g i j := by
  have h (j k : I) : g j k - g j k * (1-2*(if j=i then 1 else 0)) *
      (1-2*(if k=i then 1 else 0)) =
      (if j=i then 2*g i k else 0) + (if k=i then 2*g i j else 0) := by
    by_cases j1 : j=i <;> by_cases k1 : k=i <;> simp [j1,k1,diag,sym] <;> ring
  simp_rw [← sum_sub_distrib, h, sum_add_distrib]
  rw [sum_comm (f:=fun j k => if j=i then 2*g i k else 0)]
  simp [← mul_sum]
  ring

omit [DecidableEq I] in
theorem strict_drop (g : I → ℝ) (pos : ∀ j, 0 ≤ g j) (j : I) (hj : 0 < g j) :
    0 < (4:ℝ) * ∑ k, g k :=
  mul_pos (by norm_num) (sum_pos' (fun k _ => pos k) ⟨j,mem_univ _,hj⟩)

#print axioms change
#print axioms strict_drop
end HiddenPurity

namespace Selector
/-- The active-block obstruction applies to matrix elements, including
    off-diagonal elements of arbitrary coherent operators. -/
theorem all_four (a b c d A B C D : Bool)
    (pinEq : xor a b = xor A B) (leftEq : xor b c = xor B C)
    (rightEq : xor c d = xor C D) (hz : a ≠ A) :
    b ≠ B ∧ c ≠ C ∧ d ≠ D := by
  revert pinEq leftEq rightEq hz
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases A <;> cases B <;> cases C <;> cases D <;> decide

theorem two_site_block {V : Type} [Zero V] (a b c d A B C D : Bool) (entry : V)
    (pinEq : entry ≠ 0 → xor a b = xor A B)
    (leftEq : entry ≠ 0 → xor b c = xor B C)
    (rightEq : entry ≠ 0 → xor c d = xor C D)
    (locality : entry ≠ 0 → (a = A ∧ b = B) ∨ c = C ∨ d = D)
    (hz : a ≠ A) : entry = 0 := by
  by_contra h
  obtain ⟨_,hc,hd⟩ := all_four a b c d A B C D (pinEq h) (leftEq h) (rightEq h) hz
  rcases locality h with e | e | e
  · exact hz e.1
  · exact hc e
  · exact hd e

#print axioms all_four
#print axioms two_site_block
end Selector
