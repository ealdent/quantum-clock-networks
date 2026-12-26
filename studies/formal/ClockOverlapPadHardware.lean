import Formal.ClockOverlapPadRegister

/-! The same predicate at every bond. Its inputs are four old cells
and the physical mark on the bond. There is no size parameter. -/
noncomputable section
namespace ClockNetwork.Overlap.Pad
open Resident Wire
open Pair (Row)
open Resident.Ring (Point back bad seam)

abbrev Bits := Bool × Bool × Bool × Bool × Bool × Bool
def left (a : Bits) := a.2.2.2.1
def right (a : Bits) := a.2.2.2.2.1
def fail (c : Bool) (p a : Bits) := if c then a.1 == p.1 else a.1 != p.1

def rail (c : Bool) (p a : Bits) :=
  (right p = right a ∧ p.2.2.1 = (a.2.2.1 ^^ localBit (right a) (fail c p a) a.2.1)) ∧
  a.2.2.2.2.2 = ink a.1 a.2.1 (left a) (right a)

def cross (c : Bool) (p q a b : Bits) :=
  (if a.1 = b.1 then a = b else left a = left b ∧ right a = right b) ∧
  left p = left a ∧
  (c = false → a.1 = left a → p.1 = left a) ∧
  (c = false → b.1 = left a → q.1 = left a) ∧
  (a.1 ≠ b.1 → ¬(p.1 ≠ q.1)) ∧
  (fail c p a = true → decide (a.1 = b.1) ≠ decide (p.1 = q.1))

def rule (c : Bool) (p q a b : Bits) := rail c p a ∧ rail c q b ∧ cross c p q a b

variable {n : ℕ}
abbrev Board (n : ℕ) := Point n × Point n

def accepts (z : Board n) := ∀ i, rule (seam i)
  (cell z.1 (back i)) (cell z.2 (back i)) (cell z.1 i) (cell z.2 i)

def board (r : Row n) : Board n := (physical r.1,physical r.2)
def Compact (r : Row n) := Local r ∧ direct r.1 ∧ direct r.2

theorem marked (x : Point n) (i : Fin n) :
    fail (seam i) (cell x (back i)) (cell x i) = bad x.1 i := by
  simp [fail,seam,cell,bad]

theorem internal (x : Point n) (i : Fin n) :
    rail (seam i) (cell x (back i)) (cell x i) ↔ within x i := by
  rw [rail,marked]
  rfl

theorem contacts {x y : Word n} (p : direct x) (q : direct y) (i : Fin n) :
    cross (seam i) (cell (physical x) (back i)) (cell (physical y) (back i))
      (cell (physical x) i) (cell (physical y) i) ↔ bond (x,y) i := by
  have e : seam i = false ↔ 0 < i.val := by simp [seam,Nat.pos_iff_ne_zero]
  rw [cross,marked]
  simp only [e,cell_eq p q]
  rfl

variable [NeZero n]

theorem support (h : 2 ≤ n) (z : Board n) :
    accepts z ↔ ∃ r, Compact r ∧ board r = z := by
  simp only [accepts,rule,internal]
  constructor
  · obtain ⟨p,q⟩ := z
    intro t
    obtain ⟨x,a,rfl⟩ := (encode p).mp (fun i => (t i).1)
    obtain ⟨y,b,rfl⟩ := (encode q).mp (fun i => (t i).2.1)
    exact ⟨(x,y),⟨(reduce h).mp (fun i => (contacts a b i).mp (t i).2.2),a,b⟩,rfl⟩
  · rintro ⟨⟨x,y⟩,⟨t,a,b⟩,rfl⟩ i
    exact ⟨(encode _).mpr ⟨x,a,rfl⟩ i,(encode _).mpr ⟨y,b,rfl⟩ i,
      (contacts a b i).mpr ((reduce h).mpr t i)⟩

theorem unique_board {r s : Row n} (a : Compact r) (b : Compact s) (e : board r = board s) :
    r = s :=
  Prod.ext (unique_word a.2.1 b.2.1 (congrArg Prod.fst e) 0)
    (unique_word a.2.2 b.2.2 (congrArg Prod.snd e) 0)

end ClockNetwork.Overlap.Pad
