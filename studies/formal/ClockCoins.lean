import Formal.ClockRecords
import Formal.ClockWallDimension

/-!
A fired parity row determines the sole compatible bit. Attach the corresponding
basis vector to it and a fixed unit vector to a blank, site by site. This
will allow us to eliminate the whole input layer, including faulty words.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {V : Type} {G : SimpleGraph V}

/-- The unique input consistent with a fired site's own row. -/
def coin (x : Word G Bool) (i : V) := xor (bit x i) (heard x i)

def Match (x : Word G Bool) (p : V → Bool) := ∀ i, x i ≠ none → p i = coin x i

section
variable [DecidableEq V]

def Sound (t : V) (x : Word G Bool) := Valid (run (parity G) (coin x)) t x

theorem fits {t : V} {x : Word G Bool} {p : V → Bool}
    (v : Valid (run (parity G) p) t x) : Match x p := by
  intro i a
  have h := recover v i
  simpa only [saved,coin,if_neg a,Option.some.injEq] using h.symm

theorem valid_iff {t : V} {x : Word G Bool} {p : V → Bool} :
    Valid (run (parity G) p) t x ↔ Sound t x ∧ Match x p := by
  constructor
  · intro v
    refine ⟨⟨⟨?_,v.honest.contents,v.honest.pair⟩,v.count⟩,fits v⟩
    intro i m b a
    rw [v.honest.output _ _ _ a,run,run,fits v i (by simp [a])]
  rintro ⟨v,r⟩
  exact ⟨⟨fun i m b a => by
    rw [v.honest.output _ _ _ a,run,run,r i (by simp [a])],
    v.honest.contents,v.honest.pair⟩,v.count⟩

end

variable (h : Program.Field V)

def aux (x : Word G Bool) : Program.Field V where
  amp i b := if x i = none then h.amp i b else if b = coin x i then 1 else 0
  unit i := by
    by_cases k : x i = none
    · simp only [if_pos k,h.unit]
    simp [k]

variable [Fintype V]

def factor (x : Word G Bool) := ∏ i, if x i = none then 1 else h.amp i (coin x i)

theorem incompatible {x : Word G Bool} {p : V → Bool} (d : ¬ Match x p) :
    init (aux h x) p = 0 := by
  unfold Match at d
  push_neg at d
  obtain ⟨i,a,b⟩ := d
  exact prod_eq_zero (mem_univ i) (by simp [aux,a,b])

theorem multiply {x : Word G Bool} {p : V → Bool} (d : Match x p) :
    init (aux h x) p * factor h x = init h p := by
  rw [init,factor,← prod_mul_distrib,init]
  apply prod_congr rfl
  intro i _
  by_cases a : x i = none
  · simp [aux,a]
  simp [aux,a,d i a]

end ClockNetwork.Fresh
