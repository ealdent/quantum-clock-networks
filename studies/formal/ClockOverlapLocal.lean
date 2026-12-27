import Formal.ClockOverlapCoordinates

/-! A contact is a possible matrix element of a local interaction:
only the indicated physical cell(s) can differ. No coordinates inside
the support are required to coincide. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident
open Resident.Ring (Mask back ahead)
variable {n : ℕ}

theorem cell_iff (x y : Word n) (i : Fin n) :
    x.cell i = y.cell i ↔ x.flags i = y.flags i ∧ x.bit = y.bit ∧
      x.field i = y.field i ∧ x.field (back i) = y.field (back i) ∧
      x.left i = y.left i ∧ x.right i = y.right i := by
  simp only [Word.cell,Word.record,Word.data,Word.input,Ring.world,see,Word.relay,
    Word.source,lamp,hide,Prod.mk.injEq]
  constructor
  · rintro ⟨a,b,p,r,l,t,_⟩
    rw [a,b] at r
    have e := congrArg (fun v => v ^^ (y.flags i && y.bit)) r
    simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at e
    rw [b,e] at p
    have d := congrArg (fun v => (v ^^ (decide (i.val = 0) && y.bit)) ^^ y.field i) p
    simp only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at d
    exact ⟨a,b,e,d,l,t⟩
  · rintro ⟨a,b,e,d,l,t⟩
    simp [a,b,e,d,l,t]

def One (i : Fin n) (x y : Word n) := ∀ j, j ≠ i → x.cell j = y.cell j
def Two (i : Fin n) (x y : Word n) :=
  ∀ j, j ≠ i → j ≠ ahead i → x.cell j = y.cell j

theorem one_iff (h : 2 ≤ n) (i : Fin n) (x y : Word n) :
    One i x y ↔ x.bit = y.bit ∧ x.field = y.field ∧ ∀ j, j ≠ i →
      x.flags j = y.flags j ∧ x.left j = y.left j ∧ x.right j = y.right j := by
  constructor
  · intro k
    have t (j) (ne : j ≠ i) := (cell_iff x y j).mp (k j ne)
    have p := t (ahead i) (Ring.sep h i).2
    refine ⟨p.2.1,?_,fun j ne => ⟨(t j ne).1,(t j ne).2.2.2.2⟩⟩
    funext j
    by_cases e : j = i
    · subst j
      simpa using p.2.2.2.1
    · exact (t j e).2.2.1
  · rintro ⟨b,e,t⟩ j ne
    exact (cell_iff _ _ _).mpr ⟨(t j ne).1,b,congrFun e _,congrFun e _,(t j ne).2⟩

theorem same_source (h : 2 ≤ n) {i : Fin n} {x y : Word n} (t : One i x y) :
    x.source = y.source := by
  obtain ⟨b,g,_⟩ := (one_iff h _ _ _).mp t
  rw [Word.source,Word.source,b,g]

theorem same_body (h : 2 ≤ n) {x y : Word n} (k : ∀ i, x.cell i = y.cell i) : x = y := by
  obtain ⟨a,b,g,l,r⟩ := x
  obtain ⟨c,d,t,m,s⟩ := y
  simp only [cell_iff] at k
  obtain ⟨_,hb,_⟩ := k ⟨0,by omega⟩
  rw [Word.mk.injEq]
  exact ⟨funext fun i => (k i).1,hb,funext fun i => (k i).2.2.1,
    funext fun i => (k i).2.2.2.2.1,funext fun i => (k i).2.2.2.2.2⟩

theorem pair_changes (h : 2 ≤ n) (x : Word n) (i : Fin n) :
    Two i x {x with field := StillGround.flip i x.field} ∧
    x.source i ≠ ({x with field := StillGround.flip i x.field} : Word n).source i := by
  constructor
  · intro j ne t
    rw [cell_iff]
    simp [StillGround.flip,ne,(Ring.before_iff i j).not.mpr t]
  · simp [Word.source,lamp,StillGround.flip,(Ring.sep h i).1]

end ClockNetwork.Overlap.Wire
