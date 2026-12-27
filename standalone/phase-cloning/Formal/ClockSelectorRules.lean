import Formal.ClockSelectorTests

/-!
One-cell leakage, a forbidden neighboring pattern and an
exchange that tests both neighbors before touching the middle.
Missing neighbors impose no condition. All other pairs have
zero penalty. No term in these rules reads the global count.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Selection
open Readout Resonance Register

variable {Y : Type} [Fintype Y] {m : ℕ}

variable (C : Family Bool Y) (i j : Fin m)

def leakage := Test.plain (1 - onSite (accept C) i) (by
  intro u v
  change dot u (v - onSite (accept C) i v) = dot (u - onSite (accept C) i u) v
  rw [dot_sub_r,dot_sub_l,onSite_sym _ (accept_sym C) i])

def checkBit (b : Bool) := atCell (bit C b) (outer_sym _) i
def exchange := atCell (difference C) (outer_sym _) i
def forbid := if FollowsBit i j then (checkBit C i false).first (checkBit C j true)
  else Test.none (ArraySpace m Y)

def guardAt (p : Fin m → Prop) (b : Bool) :=
  if h : ∃ r, p r then checkBit C h.choose b else Test.pass (ArraySpace m Y)

def controls := (guardAt C (fun j => FollowsBit j i) true).first
    (guardAt C (FollowsBit i) false)
def move := (controls C i).first (exchange C i)

theorem leaks (u : ArraySpace m Y → ℂ) :
    (leakage C i).act u = u - onSite (accept C) i u := rfl

theorem no_leakage (a : Bits m) : (leakage C i).act (string C a) = 0 := by
  rw [leaks,accepted,sub_self]

theorem check_string (b : Bool) (a : Bits m) :
    (checkBit C i b).act (string C a) = if a i = b then string C a else 0 :=
  at_bit C i a b

theorem forbid_act (a : Bits m) :
    (forbid C i j).act (string C a) = if Fault a i j then string C a else 0 := by
  rw [forbid,Fault]
  split
  next p =>
    rw [Test.first_act,check_string]
    by_cases b : a i = false
    · simp [p,b,check_string]
    simp [p,b]
  next p => rw [if_neg (by simp [p])]; rfl

theorem forbid_back (a : Bits m) :
    (forbid C i j).back (string C a) = if Fault a i j then string C a else 0 := by
  rw [forbid,Fault]
  split
  next p =>
    change (checkBit C i false).act ((checkBit C j true).act (string C a)) = _
    rw [check_string]
    by_cases b : a j = true
    · simp [p,b,check_string]
    simp [p,b]
  next p => rw [if_neg (by simp [p])]; rfl

theorem guard_back (p : Fin m → Prop) (b : Bool) :
    (guardAt C p b).back = (guardAt C p b).act := by
  rw [guardAt]; split <;> rfl

theorem guard_string (a : Bits m) (p : Fin m → Prop) (b : Bool)
    (h : ∀ x y, p x → p y → x = y) :
    (guardAt C p b).act (string C a) =
    if ∀ j, p j → a j = b then string C a else 0 := by
  rw [guardAt]
  split
  next e =>
    rw [check_string]
    have k : (∀ j, p j → a j = b) ↔ a e.choose = b :=
      ⟨fun t => t _ e.choose_spec,fun t j y => by rw [h _ _ y e.choose_spec,t]⟩
    simp only [k]
  next e =>
    rw [if_pos (fun j hj => False.elim (e ⟨j,hj⟩))]
    rfl

end ClockNetwork.Selection
