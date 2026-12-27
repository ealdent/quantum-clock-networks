import Formal.ClockOverlapInformation

/-! Parametrise the support of the local constraints. These are
coordinates for single words. No relation between their occupants
is used. Both pads are free. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident
open Resident.Ring (Mask Data world bad ahead back)
variable {n : ℕ}

/-- Two algebraic coordinates remove the flags from the parity equations. -/
def lamp (b : Bool) (g : Mask n) (i : Fin n) :=
  (g (back i) ^^ g i) ^^ (decide (i.val = 0) && b)
def hide (a : Mask n) (b : Bool) (g : Mask n) (i : Fin n) := g i ^^ (a i && b)

theorem undo (a : Mask n) (b : Bool) (g : Mask n) : hide a b (hide a b g) = g := by
  funext i
  simp [hide]

theorem rearrange (a : Mask n) (b : Bool) (g q : Mask n) (i : Fin n) :
    FitsAt a q (Book.blank b) (hide a b g) i ↔ q i = lamp b g i := by
  have t : ∀ c d u v x y z : Bool,
      (v ^^ (d && z)) = ((u ^^ (c && z)) ^^
        localBit z (if x then c == d else c != d) y) ↔
          y = ((v ^^ u) ^^ (x && z)) := by decide
  simpa only [FitsAt,Book.blank,hide,lamp,bad,true_and,decide_eq_true_eq] using
    t (a i) (a (back i)) (g i) (g (back i)) (decide (i.val = 0)) (q i) b

theorem generated (a : Mask n) (b : Bool) (g : Mask n) :
    Allowed a (lamp b g) (Book.blank b) (hide a b g) :=
  fun i => (rearrange _ _ _ _ i).mpr rfl

structure Word (n : ℕ) where
  flags : Mask n
  bit : Bool
  field : Mask n
  left : Mask n
  right : Mask n

def Word.source (x : Word n) := lamp x.bit x.field
def Word.relay (x : Word n) := hide x.flags x.bit x.field
def Word.input (x : Word n) : Data n := ((x.source,x.relay),x.left,x.right)
def Word.data (x : Word n) := world x.input
def Word.record (x : Word n) := (see x.flags x.data,x.bit)
def Word.cell (x : Word n) (i : Fin n) :=
  (x.flags i,x.bit,x.source i,x.relay i,x.left i,x.right i,x.record.1.mark i)

theorem sound (x : Word n) : Wired x.flags (Book.blank x.bit) x.input :=
  generated _ _ _

variable [NeZero n]

theorem output (x : Word n) : x.bit = obstructed x.source := answer (sound x) 0

theorem readout (x : Word n) : x.record = view x.flags x.data :=
  actual (sound x) 0

/-- Every admitted row at any flag word occurs in these coordinates. -/
theorem onto (a : Mask n) {z : Mask n} {u : Data n} (k : Wired a z u) :
    ∃ x : Word n, x.flags = a ∧ Book.blank x.bit = z ∧ x.input = u := by
  obtain ⟨⟨q,r⟩,l,t⟩ := u
  change Allowed a q z r at k
  have eq := ((fixed _ _ _ _ 0).mp k).1
  let b := z 0
  let g := hide a b r
  have R : hide a b g = r := undo _ _ _
  have A : Allowed a q (Book.blank b) (hide a b g) := by rw [R]; exact eq ▸ k
  have Q : q = lamp b g := funext fun i => (rearrange _ _ _ _ i).mp (A i)
  refine ⟨⟨a,b,g,l,t⟩,rfl,eq.symm,?_⟩
  change ((lamp b g,hide a b g),l,t) = _
  rw [R,← Q]

end ClockNetwork.Overlap.Wire
