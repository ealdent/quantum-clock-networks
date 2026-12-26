import Formal.ClockOverlapNotebook
import Formal.ClockOverlapReadout

/-! A tensor product realisation. Each site carries a flag and one
spin. The two incident readings are encoded in one spin using their
local parity constraint. The inactive spin value is zero. -/
noncomputable section
namespace ClockNetwork.Overlap.Book
open Finset Resident Resident.Ring Resident.Ring.Panel StillGround
variable {n : ℕ}

abbrev Raw (n : ℕ) := Mask n × Mask n
def penalty (x : Raw n) := (faults x.1).card - 1 +
  (univ.filter fun i => !bad x.1 i && x.2 i).card

/-- If just one of the two adjacent bonds fails, exchange their spins.
Only the reading at the failed end changes coordinate. The same rule
is used for the reverse contact. -/
def place (q : Mask n) (i : Fin n) (x : Raw n) (j : Fin n) : Bool :=
  if j = i then x.2 (ahead i) ^^ (!bad x.1 i && q i && !x.1 i)
  else if j = ahead i then x.2 i ^^ (bad x.1 i && q i && x.1 i)
  else x.2 j

def bond (q : Mask n) (i : Fin n) (x : Raw n) : Raw n :=
  if gate x.1 i then (flip i x.1,place q i x) else x

def invert (i : Fin n) (x : Raw n) : Raw n := (x.1,flip i x.2)

theorem back_spin (i : Fin n) : Function.Involutive (invert i) := by
  intro x
  simp [invert]

theorem back_bond (h : 2 ≤ n) (q : Mask n) (i : Fin n) :
    Function.Involutive (bond q i) := by
  intro x
  cases g : gate x.1 i with
  | false => simp [bond,g]
  | true =>
    simp only [bond,g,if_true,gate_flip h]
    apply Prod.ext
    · exact flip_flip _ _
    funext j
    have k := (sep h i).2
    by_cases a : j = i
    · subst j
      simp [place,k,flip_fault h,StillGround.flip]
    by_cases b : j = ahead i
    · subst j
      simp [place,k,flip_fault h,StillGround.flip]
    simp [place,a,b]

theorem outside (q : Mask n) (i j : Fin n) (a : j ≠ i) (b : j ≠ ahead i) (x : Raw n) :
    (bond q i x).1 j = x.1 j ∧ (bond q i x).2 j = x.2 j := by
  rw [bond]
  split <;> simp [StillGround.flip,place,a,b]

def localData (x : Raw n) (i : Fin n) := (x.1 (back i),x.1 i,x.1 (ahead i),x.2 i,x.2 (ahead i))

theorem local_rule (i : Fin n) (x y : Raw n) (u : localData x i = localData y i)
    (q r : Mask n) (eq : q i = r i) :
    ((bond q i x).1 i,(bond q i x).2 i,(bond q i x).2 (ahead i)) =
    ((bond r i y).1 i,(bond r i y).2 i,(bond r i y).2 (ahead i)) := by
  simp only [localData,Prod.mk.injEq] at u
  obtain ⟨a,b,c,d,t⟩ := u
  have same : gate x.1 i = gate y.1 i := by simp [gate,bad,a,b,c]
  rw [bond,bond,same]
  split <;> simp [place,StillGround.flip,bad,a,b,d,t,eq]

variable [NeZero n]

def embed (z : Legal n × Bool) : Raw n :=
  (z.1.val,fun j => if j = site z.1 then z.2 else false)

theorem distinct : Function.Injective (embed (n := n)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have t : a = c := Subtype.ext (congrArg Prod.fst e)
  subst c
  have p := congrFun (congrArg Prod.snd e) (site a)
  simpa [embed] using p

theorem clean (x : Raw n) : penalty x = 0 ↔ ∃ z, x = embed z := by
  have t : (univ.filter fun i => !bad x.1 i && x.2 i).card = 0 ↔
      ∀ i, bad x.1 i = false → x.2 i = false := by
    simp [card_eq_zero,filter_eq_empty_iff]
  rw [penalty,Nat.add_eq_zero,t]
  constructor
  · rintro ⟨e,k⟩
    have := unavoidable x.1
    let a : Legal n := ⟨x.1,by unfold Good;omega⟩
    refine ⟨(a,x.2 (site a)),Prod.ext rfl ?_⟩
    funext i
    change x.2 i = if i = site a then _ else _
    split
    · subst i; rfl
    · next ne => exact k i (Bool.eq_false_iff.mpr (fun u => ne ((localize a i).mp u)))
  · rintro ⟨⟨a,b⟩,rfl⟩
    refine ⟨by simp [embed,one],?_⟩
    intro i
    by_cases t : i = site a <;> simp [embed,t,(localize a _).mpr rfl]

end ClockNetwork.Overlap.Book
