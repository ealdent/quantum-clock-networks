import Formal.ClockOverlapPadHardware

/-! The two pads are determined by a flag pair and a lamp assignment.
The last unspecified bit is a relay, which never enters the visible
report. Fix its value at any one site to count the possibilities. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open RingPair (Admitted anchor side)
open Resident.Ring (Mask Legal turn)
variable {n : ℕ} [NeZero n] {r s : Row n}

theorem visible_left (h : 2 ≤ n) (p : Local r) (q : Local s)
    (a : r.1.flags = s.1.flags) (d : r.2.flags = s.2.flags) : r.1.left = s.1.left := by
  obtain ⟨t,b,e,k⟩ := checked.mp p
  obtain ⟨_,c,f,l⟩ := checked.mp q
  rw [← a,← d] at l
  rw [e,f,(shared h t).unique k l]

theorem words_equal {x y : Word n} (p : direct x) (q : direct y)
    (a : x.flags = y.flags) (v : x.source = y.source)
    (l : x.left = y.left) {i : Fin n} (k : x.relay i = y.relay i) : x = y := by
  have eq : (x.right,x.relay) = (y.right,y.relay) := by
    apply (Wire.extend y.flags y.source i (y.relay i)).unique
    · refine ⟨?_,k⟩
      change Allowed y.flags y.source x.right x.relay
      rw [← a,← v,p]
      exact sound x
    · exact ⟨show Allowed y.flags y.source y.right y.relay by rw [q]; exact sound y,rfl⟩
  obtain ⟨right_eq,relay_eq⟩ := Prod.mk.inj eq
  have g : x.input = y.input := Prod.ext (Prod.ext v relay_eq) (Prod.ext l right_eq)
  exact unique_word p q (by rw [physical,physical,g,a]) i

omit [NeZero n] in
theorem partner (h : 2 ≤ n) (p : Admitted r) (q : Admitted s)
    (a : r.1.flags = s.1.flags) (e : side r = side s) :
    r.2.flags = s.2.flags := by
  calc
    r.2.flags = (anchor r.1 r.1.flags (side r)).2.flags :=
      congrArg (fun t : Row n => t.2.flags) (RingPair.recover h p)
    _ = (anchor s.1 s.1.flags (side s)).2.flags := by rw [a,e]; cases side s <;> rfl
    _ = s.2.flags := congrArg (fun t : Row n => t.2.flags) (RingPair.recover h q).symm

theorem determine (h : 2 ≤ n) (p : Compact r) (q : Compact s)
    (a : r.1.flags = s.1.flags) (e : side r = side s)
    (v : r.1.source = s.1.source) {i : Fin n} (k : r.1.relay i = s.1.relay i) : r = s := by
  have x := valid p.1
  have y := valid q.1
  have l := visible_left h p.1 q.1 a (partner h x y a e)
  have f := words_equal p.2.1 q.2.1 a v l k
  refine (RingPair.recover h x).trans (Eq.trans ?_ (RingPair.recover h y).symm)
  rw [f,e]

theorem any_source (a v : Mask n) (i : Fin n) (k : Bool) :
    ∃ x : Word n, direct x ∧ x.flags = a ∧ x.source = v ∧ x.relay i = k := by
  let w : World (Fin n) := ⟨v,Book.blank false,Book.blank (obstructed v)⟩
  obtain ⟨z,u,l,p,c,_⟩ := completion a w i k
  obtain ⟨x,e,_,rfl⟩ := onto _ l
  have g : x.source = v := congrArg World.source p
  have d : x.right = Book.blank (obstructed v) := congrArg World.right p
  exact ⟨x,by rw [direct,output,g,d],e,g,c⟩

omit [NeZero n] in
theorem direction (h : 2 ≤ n) (x : Word n) (a : Legal n) (u : Bool) :
    side (anchor x a.val u) = u := by
  cases u
  · have d : lift turn.symm {x with flags := a.val} ≠ lift turn {x with flags := a.val} :=
      fun e => (Ring.alternatives h _ a.property).2.2 (congrArg Word.flags e.symm)
    simp [side,anchor,d]
  · simp [side,anchor]

end ClockNetwork.Overlap.Pad
