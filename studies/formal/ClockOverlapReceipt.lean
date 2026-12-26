import Formal.ClockOverlapSyndrome
import Formal.ClockOverlapStationary

/-! Take the local source bits to be the old hidden lamps. The two
port values are functions of one ordinary visible report. A spare
lamp can play the role of the hidden symbol. -/
noncomputable section
namespace ClockNetwork.Overlap
open Resident
open Resident.Ring (Mask Legal Data world bad)
variable {n : ℕ}

def ports (r : Report (Fin n)) (i : Fin n) := (r.left i, r.right i ^^ r.mark i)

theorem visible (a : Mask n) (w : World (Fin n)) (i : Fin n) :
    ports (see a w) i = port (Resident.read (see a w) i) (w.left i) := by
  rw [decoded]
  simp only [see,ports,port,ink]
  cases a i <;> cases w.source i <;> cases w.left i <;> cases w.right i <;> rfl

theorem old_ports [NeZero n] (a : Legal n) (q : Mask n) (i : Fin n)
    (t : bad a.val i = true) (x : Bool × Bool) :
    (∃ w : World (Fin n), w.source = q ∧ ports (see a.val w) i = x) ↔
      allowed (Book.test q a) x := by
  rw [Book.nearby q a i t,possibilities]
  constructor
  · rintro ⟨w,rfl,rfl⟩
    rw [visible,decoded,Bool.and_comm]
    rfl
  · intro eq
    refine ⟨⟨q,Book.blank x.1,Book.blank false⟩,rfl,?_⟩
    rw [visible,decoded,Bool.and_comm]
    exact eq.symm

theorem sign_answer {V : Type} [Fintype V] (q : V → Bool) :
    sign (obstructed q) = loop q := by
  rcases alternatives q with h|h
  · rw [no h,h,sign_false]
  · rw [yes h,h,sign_true]

theorem reversed (q : Mask n) (i : Fin n) :
    obstructed (StillGround.flip i q) = !obstructed q := by
  rcases alternatives q with h|h
  · rw [no h,yes (by rw [Book.change,h])]; rfl
  · rw [yes h,no (by rw [Book.change,h,neg_neg])]; rfl

namespace Wire
variable [NeZero n]

/-- The old secondary lamp supplies r. The old visible pads and mark
have no additional restrictions. There is one new visible bit per cell. -/
def Wired (a z : Mask n) (u : Data n) := Allowed a u.1.1 z u.1.2

theorem completion (a : Mask n) (w : World (Fin n)) (i : Fin n) (b : Bool) :
    ∃ z u, Wired a z u ∧ world u = w ∧ u.1.2 i = b ∧ z i = obstructed w.source := by
  obtain ⟨⟨z,r⟩,⟨k,p⟩,_⟩ := extend a w.source i b
  exact ⟨z,((w.source,r),w.left,w.right),k,rfl,p,answer k i⟩

def view (a : Mask n) (w : World (Fin n)) := (see a w,obstructed w.source)

theorem actual {a z : Mask n} {u : Data n} (k : Wired a z u) (i : Fin n) :
    (see a (world u),z i) = view a (world u) :=
  Prod.ext rfl (answer k i)

/-- No function of the whole original report can supply the new
reading if even one flag is dark. Both completions are physical. -/
theorem new_record (a : Mask n) (w : World (Fin n)) (i j : Fin n) (d : a j = false) :
    ∃ z z' u u', Wired a z u ∧ Wired a z' u' ∧ world u = w ∧
      see a (world u) = see a (world u') ∧ z i ≠ z' i := by
  obtain ⟨z,u,k,p,_,t⟩ := completion a w i false
  obtain ⟨z',u',k',p',_,t'⟩ := completion a (twin j w) i false
  refine ⟨z,z',u,u',k,k',p,by rw [p,p',unseen d],?_⟩
  rw [t,t']
  change obstructed w.source ≠ obstructed (StillGround.flip j w.source)
  rw [reversed]
  cases obstructed w.source <;> decide

end Wire
end ClockNetwork.Overlap
