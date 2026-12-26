import Formal.ClockCompatible
import Formal.ClockConflict

/-!
At each activation mix a new local input with the received bit. The
record stores both the receipt and the transformed output. This is
one translation-invariant rule, independent of the starting site.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Reuse Relation

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

def parity (G : SimpleGraph V) : Board G Bool :=
  fun _ b m => xor b (decide (∃ j, m.val j = some true))

def bit (x : Word G Bool) (i : V) := (sent x i).getD false
def heard (x : Word G Bool) (i : V) := decide (∃ j, slot x i j = some true)

def saved (x : Word G Bool) (i : V) :=
  if x i = none then none else some (xor (bit x i) (heard x i))

variable {p q : V → Bool} {t i j k : V} {x y : Word G Bool}

theorem output (v : Valid (run (parity G) p) t x) (a : x i ≠ none) :
    bit x i = xor (p i) (heard x i) := by
  obtain ⟨⟨m,b⟩,e⟩ := Option.ne_none_iff_exists'.mp a
  simp [bit,sent,e,v.honest.output i _ _ e,run,parity,heard,slot]

theorem recover (v : Valid (run (parity G) p) t x) (i : V) :
    saved x i = if x i = none then none else some (p i) := by
  by_cases a : x i = none
  · rw [saved,if_pos a,if_pos a]
  rw [saved,if_neg a,if_neg a,output v a]
  cases p i <;> cases heard x i <;> rfl

omit [DecidableEq V] in
theorem stable (e : x i = y i) : saved x i = saved y i := by
  simp only [saved,bit,sent,e,heard,slot]

theorem hear_edge (v : Valid (run (parity G) p) t x) (s : sees x j i) :
    heard x j = bit x i := by
  have eq : (∃ k, slot x j k = some true) ↔ sent x i = some true := by
    constructor
    · rintro ⟨k,e⟩
      have d : sees x j k := by rw [sees,e]; simp
      rw [v.single s d,← v.honest.contents _ _ d,e]
    exact fun h => ⟨i,(v.honest.contents _ _ s).trans h⟩
  rw [heard,bit]
  simp only [eq]
  cases sent x i with
  | none => rfl
  | some b => cases b <;> rfl

theorem previous (v : Valid (run (parity G) p) t x) (s : sees x j i) :
    bit x j = xor (p j) (bit x i) := by rw [output v (sees_active s),hear_edge v s]

theorem untouched (v : Valid (run (parity G) p) t x) (e : x t ≠ none) :
    bit x t = p t := by rw [output v e]; simp [heard,v.empty]

/-- The test uses the two settings and their output bits. No clock
labels, receipt registers, colors or origin are required. -/
theorem direction (v : Valid (run (parity G) p) t x)
    (e : G.Adj i j) (u : x i ≠ none) (w : x j ≠ none) (d : p i ≠ p j) :
    sees x j i ↔ xor (bit x i) (bit x j) = p j := by
  by_cases a : sees x j i
  · rw [previous v a]; simp [a]; cases bit x i <;> cases p j <;> rfl
  have b := (v.honest.pair i j e u w).mpr a
  rw [previous v b]; simp [a,d]

theorem archive (g : Policy G Bool) (m : Move g j x y) (u : x i ≠ none) :
    saved x i = saved y i := by
  have d : i ≠ j := by rintro rfl; exact u m.1.1
  exact stable (m.elsewhere d).symm

end ClockNetwork.Records
