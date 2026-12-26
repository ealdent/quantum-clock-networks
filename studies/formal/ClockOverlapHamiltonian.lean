import Formal.ClockOverlapInternal

/-! One physical realisation on the space defined by the hard
constraints. Each cell has three independent local comparisons.
The bit values on the other cells are untouched. -/
noncomputable section
namespace ClockNetwork.Overlap.Wire
open Resident
open Resident.Ring (Mask)
variable {n : ℕ}

abbrev Knob (n : ℕ) := Fin n × Option Bool
def compareCell (p : Knob n) (x : Word n) : Word n :=
  match p.2 with
  | none => {x with flags := StillGround.flip p.1 x.flags}
  | some false => {x with left := StillGround.flip p.1 x.left}
  | some true => {x with right := StillGround.flip p.1 x.right}

def device (n : ℕ) : Law (Word n) (Knob n) where
  cost _ := 0
  move := compareCell
  twice := by
    rintro ⟨i,_ | (_|_)⟩ x <;> simp [compareCell]

theorem here (h : 2 ≤ n) (p : Knob n) (x : Word n) : One p.1 (compareCell p x) x := by
  obtain ⟨i,_ | (_|_)⟩ := p <;> simp [one_iff h,compareCell,StillGround.flip]

/-- In the physical basis the extra hidden lamp is complemented
precisely when the display is true. The source is used locally. -/
theorem local_flag (x : Word n) (i : Fin n) :
    (compareCell (i,none) x).cell i =
    (!x.flags i,x.bit,x.source i,x.relay i ^^ x.bit,x.left i,x.right i,
      x.record.1.mark i ^^ x.source i) := by
  have aux (a b g : Bool) : (g ^^ (!a && b)) = (g ^^ (a && b) ^^ b) := by
    cases a <;> cases b <;> cases g <;> rfl
  simp [Word.cell,compareCell,Word.record,Word.relay,Word.data,Word.input,Ring.world,
    see,Word.source,hide,StillGround.flip,aux,toggle_ink]

theorem local_pad (x : Word n) (i : Fin n) (d : Bool) :
    (compareCell (i,some d) x).cell i =
    (x.flags i,x.bit,x.source i,x.relay i,x.left i ^^ !d,x.right i ^^ d,
      !x.record.1.mark i) := by
  have aux (a b l r : Bool) :
      ink a b (!l) r = !ink a b l r ∧ ink a b l (!r) = !ink a b l r := by
    cases a <;> cases b <;> cases l <;> cases r <;> decide
  cases d <;> simp [Word.cell,compareCell,Word.record,Word.relay,Word.data,Word.input,
    Ring.world,see,Word.source,hide,StillGround.flip,(aux _ _ _ _).1,(aux _ _ _ _).2]

theorem fits (f : Word n → ℂ) :
    (device n).Fit f ↔ ∃ d : Bool → Mask n → ℂ, ∀ x, f x = d x.bit x.field := by
  constructor
  · intro k
    refine ⟨fun b g => f (sample b g),?_⟩
    rintro ⟨a,b,g,l,r⟩
    let c : Mask n := Book.blank false
    exact (free (fun u => f ⟨u,b,g,l,r⟩)
      (fun i u => k.2 (i,none) ⟨u,b,g,l,r⟩) a c).trans <|
        (free (fun u => f ⟨c,b,g,u,r⟩)
          (fun i u => k.2 (i,some false) ⟨c,b,g,u,r⟩) l c).trans
          (free (fun u => f ⟨c,b,g,c,u⟩)
            (fun i u => k.2 (i,some true) ⟨c,b,g,c,u⟩) r c)
  · rintro ⟨d,t⟩
    refine ⟨by simp [device],?_⟩
    rintro ⟨i,_ | (_|_)⟩ x <;> rw [t,t x] <;> rfl

theorem joint (h : 2 ≤ n) (f : Word n → ℂ) :
    (device n).energy f = 0 ↔ Invariant One f := by
  rw [Law.energy_zero,fits,single_class h]

end ClockNetwork.Overlap.Wire
