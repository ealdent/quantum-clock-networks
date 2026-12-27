import Formal.ClockCoins

/-!
Local involutions of the full record alphabet. One exchanges the two
output labels, the other the two labels in a single incoming slot.
Absent symbols remain absent. Distinct register operations commute.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

def toggle (a : Option Bool) : Option Bool := a.map Bool.not
@[simp] theorem twice_toggle (a : Option Bool) : toggle (toggle a) = a := by
  cases a <;> simp [toggle]

@[simp] theorem toggle_none (a : Option Bool) : toggle a = none ↔ a = none := by
  cases a <;> simp [toggle]

theorem changed {a : Option Bool} (k : a ≠ none) : toggle a ≠ a := by
  cases a with
  | none => contradiction
  | some b => cases b <;> decide

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]
variable (i j a b : V) (x : Word G Bool)

def invert (x : Word G Bool) := Function.update x i ((x i).map fun v => (v.1,!v.2))

def switchView (m : View G Bool j) : View G Bool j :=
  ⟨fun k => if k = i then toggle (m.val k) else m.val k,fun k t => by simp [m.property k t,toggle]⟩

def switch (x : Word G Bool) := Function.update x j
  ((x j).map fun v => (switchView i j v.1,v.2))

theorem inverted : invert i (invert i x) = x := by
  funext k
  by_cases h : k = i
  · subst k
    simp only [invert,Function.update_self]
    cases x i <;> simp
  simp [invert,h]

theorem restored (m : View G Bool j) : switchView i j (switchView i j m) = m := by
  ext k
  by_cases h : k = i <;> simp [switchView,h]

theorem switched : switch i j (switch i j x) = x := by
  funext k
  by_cases h : k = j
  · subst k
    simp only [switch,Function.update_self]
    cases x j <;> simp [restored]
  simp [switch,h]

theorem commute (k : i ≠ j) :
    switch i j (invert i x) = invert i (switch i j x) := by
  funext v
  by_cases d : v = i
  · subst v; simp [switch,invert,k]
  by_cases c : v = j
  · subst v; simp [switch,invert,k.symm]
  simp [switch,invert,d,c]

@[simp] theorem invert_blank : invert i x a = none ↔ x a = none := by
  by_cases k : a = i
  · subst a; simp [invert]
  simp [invert,k]

@[simp] theorem switch_blank : switch i j x a = none ↔ x a = none := by
  by_cases k : a = j
  · subst a; simp [switch]
  simp [switch,k]

theorem invert_sent : sent (invert i x) a = if a = i then toggle (sent x a) else sent x a := by
  by_cases k : a = i
  · subst a; simp [sent,invert,toggle,Function.comp_def]
  simp [sent,invert,k]

theorem switch_slot : slot (switch i j x) a b =
    if a = j ∧ b = i then toggle (slot x a b) else slot x a b := by
  by_cases k : a = j
  · subst a; simp only [switch,slot,Function.update_self]
    cases x j <;> by_cases d : b = i <;> simp [switchView,d,toggle]
  simp [slot,switch,k]

@[simp] theorem invert_slot : slot (invert i x) a b = slot x a b := by
  by_cases k : a = i
  · subst a; simp only [invert,slot,Function.update_self]
    cases x i <;> rfl
  simp [slot,invert,k]

@[simp] theorem switch_sent : sent (switch i j x) a = sent x a := by
  by_cases k : a = j
  · subst a; simp [sent,switch,Function.comp_def]
  simp [sent,switch,k]

@[simp] theorem invert_sees : sees (invert i x) a b ↔ sees x a b := by simp [sees]

@[simp] theorem switch_sees : sees (switch i j x) a b ↔ sees x a b := by
  rw [sees,sees,switch_slot]
  split_ifs <;> simp

end ClockNetwork.Fresh
