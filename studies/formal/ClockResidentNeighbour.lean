import Formal.ClockResidentRates

/-! Multiply the sign from the original detector by X on one neighbouring
mark. No padding, lamp read or previous flag measurement is required.
The choice uses the seam and one adjacent flag. On the empty pair we
use a dark mark. That pair can still contribute to the ordinary sign. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open StillGround Finset ComplexConjugate
variable {n m : ℕ}

def beside (a : Mask n) (i : Fin n) :=
  if i.val = 0 ∨ a (ahead i) = true then ahead i else back i

theorem choice (a : Mask n) (i : Fin n) :
    beside a i = back i ∨ beside a i = ahead i := by
  unfold beside
  split <;> simp

theorem chooses_old (e : Edge m) {j : Fin (2*m)}
    (h : Exposed (endAt e false).val (site e.2) j) :
    j = beside (endAt e false).val (site e.2) := by
  obtain ⟨b,k⟩ := e
  change Exposed (stripe b (site k).val) (site k) j at h
  change j = beside (stripe b (site k).val) (site k)
  rw [exposed_iff] at h
  cases b <;> simp [site,place,beside,ahead,back,stripe,Fin.ext_iff] at h ⊢ <;>
    split_ifs <;> simp_all <;> omega

variable [NeZero m]

def near (a : Mask (2*m)) := beside a (ports.index a)

theorem untouched (a : Mask (2*m)) (k : Fin m) : near a ≠ site k := by
  let l := select (fun j : Fin m => gate a (site j))
  change beside a (site l) ≠ site k
  rcases choice a (site l) with h|h
  · exact h.symm ▸ (only_odd l k).1
  · exact h.symm ▸ (only_odd l k).2

theorem separate (a : Mask (2*m)) : near a ≠ ports.index a :=
  untouched a (select (fun j : Fin m => gate a (site j)))

theorem stable (a : Mask (2*m)) :
    near (StillGround.flip (ports.index a) a) = near a := by
  have h : 2 ≤ 2*m := by have := NeZero.pos m; omega
  simp [near,beside,ports.stable,StillGround.flip,(sep h (ports.index a)).2]

def flipMark (z : Point (2*m)) : Point (2*m) :=
  (z.1,z.2.1,StillGround.flip (near z.1) z.2.2)

/-- A change of coordinates for the second sign, controlled by the
selected flag. It need only be implemented on the legal subspace. -/
def control (a : Mask (2*m)) (d : Mask (2*m)) : Mask (2*m) :=
  if a (ports.index a) then StillGround.flip (near a) d else d

theorem twice (a d : Mask (2*m)) : control a (control a d) = d := by
  cases h : a (ports.index a) <;> simp [control,h]

def C : Point (2*m) ≃ Point (2*m) :=
  let p := fun z : Point (2*m) => (z.1,z.2.1,control z.1 z.2.2)
  ⟨p,p,fun z => by simp [p,twice],fun z => by simp [p,twice]⟩

theorem keeps (a d : Mask (2*m)) (k : Fin m) : control a d (site k) = d (site k) := by
  unfold control
  split <;> simp [StillGround.flip,(untouched a k).symm]

theorem parity (z : Point (2*m)) : ports.parity (C z) = ports.parity z := by
  have v : control z.1 z.2.2 (ports.index z.1) = z.2.2 (ports.index z.1) :=
    keeps z.1 z.2.2 (select (fun j : Fin m => gate z.1 (site j)))
  simp [Port.parity,C,v]

theorem exchange (z : Point (2*m)) (x : Bool) :
    flipMark (ports.target x z) = ports.target x (flipMark z) := by
  cases x <;> simp [flipMark,Port.target,stable]
  funext j
  simp only [StillGround.flip]
  split_ifs <;> simp_all

theorem transformed (z : Point (2*m)) (x : Bool) :
    C (ports.target x (C z)) = flipMark (ports.target x z) := by
  have h : StillGround.flip (ports.index z.1) z.1 (ports.index z.1) = !z.1 (ports.index z.1) := by
    simp [StillGround.flip]
  cases x <;> cases ha : z.1 (ports.index z.1) <;>
    simp [C,Port.target,control,ports.stable,stable,flipMark,h,ha]
  funext j
  simp only [StillGround.flip]
  split_ifs <;> simp_all

theorem same_reading (f : Point (2*m) → ℂ) :
    ports.O (f ∘ C) ∘ C = ports.O (f ∘ flipMark) := by
  funext z
  simp only [Port.O,Function.comp_apply,transformed,parity]

theorem commutes (f : Point (2*m) → ℂ) :
    ports.O (f ∘ flipMark) = ports.O f ∘ flipMark := by
  funext z
  have h : ports.parity (flipMark z) = ports.parity z := by
    simp [Port.parity,flipMark,StillGround.flip,(separate z.1).symm]
  simp only [Port.O,Function.comp_apply,exchange,h]

theorem observed (f : Point (2*m) → ℂ) :
    signal (f ∘ C) = (Law.inner f (ports.O f ∘ flipMark)).re := by
  rw [signal,Law.inner,← Equiv.sum_comp C (fun z => conj ((f ∘ C) z) * ports.O (f ∘ C) z)]
  have h := (same_reading f).trans (commutes f)
  have ht (z : Point (2*m)) : C (C z) = z := by simp [C,twice]
  apply congrArg Complex.re
  refine sum_congr rfl fun z _ => ?_
  simp only [Function.comp_apply,ht]
  rw [show ports.O (f ∘ C) (C z) = _ from congrFun h z]
  rfl

end ClockNetwork.Resident.Ring.Side
