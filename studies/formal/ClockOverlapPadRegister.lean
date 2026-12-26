import Formal.ClockOverlapPadBonds

/-! Use the right pad as the parity display. The original six physical
bits of Resident.Ring.Point are the entire input. No separate copy of
the parity and no correctness condition on a whole word is assumed. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open Resident.Ring (Mask back Point)
variable {n : ℕ} [NeZero n]

def direct (x : Word n) := x.right = Book.blank x.bit
def physical (x : Word n) : Point n := (x.flags,x.input,Ring.plain x.flags x.input)

def within (p : Point n) (i : Fin n) :=
  let a := p.1
  let d := p.2.1
  FitsAt a d.1.1 d.2.2 d.1.2 i ∧
  p.2.2 i = ink (a i) (d.1.1 i) (d.2.1 i) (d.2.2 i)

theorem encode (p : Point n) :
    (∀ i, within p i) ↔ ∃ x, direct x ∧ physical x = p := by
  constructor
  · obtain ⟨a,u,m⟩ := p
    intro t
    have w : Wired a u.2.2 u := fun i => (t i).1
    obtain ⟨x,f,k,q⟩ := onto _ w
    have e : Ring.plain a u = m := funext fun i => (t i).2.symm
    refine ⟨x,?_,by rw [physical,q,f,e]⟩
    exact (congrArg (fun d : Ring.Data n => d.2.2) q).trans k.symm
  · rintro ⟨x,t,rfl⟩ i
    have f : FitsAt x.flags x.source x.right x.relay i := by rw [t]; exact sound x i
    exact ⟨f,rfl⟩

omit [NeZero n] in
theorem unique_word {x y : Word n} (e : direct x) (f : direct y)
    (h : physical x = physical y) (i : Fin n) : x = y := by
  have p := congrArg Prod.fst h
  have q : x.input = y.input := congrArg (fun v : Point n => v.2.1) h
  have v : x.right = y.right := congrArg (fun d : Ring.Data n => d.2.2) q
  have b : x.bit = y.bit := congrFun (e.symm.trans (v.trans f)) i
  have k : x.relay = y.relay := congrArg (fun d : Ring.Data n => d.1.2) q
  have z : x.left = y.left := congrArg (fun d : Ring.Data n => d.2.1) q
  change x.flags = y.flags at p
  have l : x.field = y.field := by
    have u (w : Word n) : hide w.flags w.bit w.relay = w.field := undo _ _ _
    rw [← u x,← u y,p,b,k]
  cases x
  cases y
  simp_all only

/-- Each cell has a flag, a hidden lamp, a relay, two pads and a mark. -/
def cell (p : Point n) (i : Fin n) :=
  (p.1 i,p.2.1.1.1 i,p.2.1.1.2 i,p.2.1.2.1 i,p.2.1.2.2 i,p.2.2 i)

omit [NeZero n] in
theorem cell_eq {x y : Word n} (e : direct x) (f : direct y) (i : Fin n) :
    cell (physical x) i = cell (physical y) i ↔ x.cell i = y.cell i := by
  change (x.flags i,x.source i,x.relay i,x.left i,x.right i,x.record.1.mark i) =
    (y.flags i,y.source i,y.relay i,y.left i,y.right i,y.record.1.mark i) ↔ _
  unfold direct at e f
  simp only [Word.cell,Prod.mk.injEq,e,f,Book.blank]
  tauto

omit [NeZero n] in
theorem read {x y : Word n} (e : direct x) (f : direct y) (i : Fin n) :
    see x.flags x.data = see y.flags y.data ↔ x.record = y.record := by
  constructor
  · intro h
    have q : x.right = y.right := congrArg Report.right h
    exact Prod.ext h (congrFun (e.symm.trans (q.trans f)) i)
  · exact congrArg Prod.fst

end ClockNetwork.Overlap.Pad
