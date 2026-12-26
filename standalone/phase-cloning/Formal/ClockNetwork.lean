import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Finset.Card

/-!
Local clock Hamiltonian, in the product basis. A site can be blank or
carry a snapshot of its neighbours and an output. Even inconsistent
snapshots are physical basis states. All time ordering is still to prove.
-/
noncomputable section
open scoped Classical

namespace ClockNetwork

abbrev View {V : Type} (G : SimpleGraph V) (B : Type) (i : V) :=
  {m : V → Option B // ∀ j, ¬G.Adj i j → m j = none}

abbrev Word {V : Type} (G : SimpleGraph V) (B : Type) :=
  (i : V) → Option (View G B i × B)

abbrev Policy {V : Type} (G : SimpleGraph V) (B : Type) :=
  (i : V) → View G B i → B

variable {V B : Type} {G : SimpleGraph V}

def blank (G : SimpleGraph V) (B : Type) : Word G B := fun _ => none

def sent (x : Word G B) (i : V) : Option B := (x i).map Prod.snd

def slot (x : Word G B) (i j : V) : Option B :=
  (x i).bind fun r => r.1.val j

def sees (x : Word G B) (i j : V) : Prop := slot x i j ≠ none

def listen (x : Word G B) (i : V) : View G B i :=
  ⟨fun j => if G.Adj i j then sent x j else none, fun _ h => if_neg h⟩

def ready (x : Word G B) (i : V) : Prop :=
  x i = none ∧ ∀ j, slot x j i = none

theorem sent_none (x : Word G B) (i : V) : sent x i = none ↔ x i = none := by
  simp [sent]

theorem slot_none {x : Word G B} {i : V} (h : x i = none) (j : V) :
    slot x i j = none := by simp [slot,h]

theorem sees_adj {x : Word G B} {i j : V} (h : sees x i j) : G.Adj i j := by
  by_contra hn
  apply h
  unfold slot
  cases x i with
  | none => rfl
  | some r => exact r.1.property j hn

theorem sees_active {x : Word G B} {i j : V} (h : sees x i j) : x i ≠ none :=
  fun e => h (slot_none e _)

theorem sees_ne {x : Word G B} {i j : V} (h : sees x i j) : i ≠ j := (sees_adj h).ne

theorem slot_congr {x y : Word G B} {i : V} (h : x i = y i) (j : V) :
    slot x i j = slot y i j := by simp only [slot,h]

theorem listen_congr {x y : Word G B} {i : V} (h : ∀ j, G.Adj i j → x j = y j) :
    listen x i = listen y i := by
  apply Subtype.ext
  funext j
  by_cases e : G.Adj i j
  · simp [listen,e,sent,h j e]
  · simp [listen,e]

theorem ready_blank (G : SimpleGraph V) (B : Type) (i : V) :
    ready (blank G B) i := ⟨rfl, fun _ => rfl⟩

variable [DecidableEq V] (f : Policy G B)

/-- The matrix term changes just register i. The reverse is its adjoint. -/
def write (x : Word G B) (i : V) : Word G B :=
  Function.update x i (some (listen x i, f i (listen x i)))

def clear (x : Word G B) (i : V) : Word G B :=
  Function.update x i none

theorem write_self (x : Word G B) (i : V) :
    write f x i i = some (listen x i, f i (listen x i)) := Function.update_self ..

theorem write_ne (x : Word G B) {i j : V} (h : j ≠ i) :
    write f x i j = x j := Function.update_of_ne h ..

theorem written (x : Word G B) (i : V) : write f x i i ≠ none := by
  rw [write_self]; exact Option.some_ne_none _

theorem clear_self (x : Word G B) (i : V) : clear x i i = none := Function.update_self ..

theorem clear_ne (x : Word G B) {i j : V} (h : j ≠ i) :
    clear x i j = x j := Function.update_of_ne h ..

theorem clear_write {x : Word G B} {i : V} (h : x i = none) :
    clear (write f x i) i = x := by
  funext j
  by_cases e : j = i
  · subst j; rw [clear_self,h]
  · rw [clear_ne _ e,write_ne _ _ e]

theorem slot_write (x : Word G B) (i j : V) :
    slot (write f x i) i j = if G.Adj i j then sent x j else none := by
  rw [slot,write_self]; rfl

theorem sees_write (x : Word G B) (i j : V) :
    sees (write f x i) i j ↔ G.Adj i j ∧ x j ≠ none := by
  by_cases e : G.Adj i j <;> simp [sees,slot_write,e,sent_none]

theorem slot_stable (x : Word G B) {i j : V} (h : j ≠ i) (k : V) :
    slot (write f x i) j k = slot x j k := slot_congr (write_ne _ _ h) _

/-- If the site was free to change, nobody cites it just after its change. -/
theorem write_unseen {x : Word G B} {i : V} (h : ready x i) (j : V) :
    slot (write f x i) j i = none := by
  by_cases e : j = i
  · subst j; simp [slot_write]
  · rw [slot_stable _ _ e,h.2]

/-- On dormant sites eligibility can only be lost by filling that same site. -/
theorem ready_write {x : Word G B} {i : V} (h : ready x i) (j : V) :
    ready (write f x i) j ↔ j ≠ i ∧ ready x j := by
  constructor
  · intro a
    have e : j ≠ i := by rintro rfl; exact written f x _ a.1
    refine ⟨e, (write_ne f x e).symm.trans a.1, fun k => ?_⟩
    by_cases b : k = i
    · subst k; exact slot_none h.1 _
    · rw [← slot_stable f x b]; exact a.2 k
  · rintro ⟨e,a⟩
    refine ⟨(write_ne f x e).trans a.1, fun k => ?_⟩
    by_cases b : k = i
    · subst k; simp [slot_write,sent,a.1]
    · rw [slot_stable _ _ b,a.2]

theorem commute (x : Word G B) {i j : V} (e : i ≠ j) (n : ¬G.Adj i j) :
    write f (write f x i) j = write f (write f x j) i := by
  have li : listen (write f x j) i = listen x i :=
    listen_congr fun k hn => write_ne _ _ (by rintro rfl; contradiction)
  have lj : listen (write f x i) j = listen x j :=
    listen_congr fun k hn => write_ne _ _ (by rintro rfl; exact n hn.symm)
  funext k
  by_cases ki : k = i
  · subst k; rw [write_ne _ _ e,write_self,write_self,li]
  by_cases kj : k = j
  · subst k; rw [write_ne _ _ e.symm,write_self,write_self,lj]
  rw [write_ne _ _ kj,write_ne _ _ ki,write_ne _ _ ki,write_ne _ _ kj]

end ClockNetwork
