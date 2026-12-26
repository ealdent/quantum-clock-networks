import Formal.ClockResidentView

/-! One undirected cycle of cells. Equal flags satisfy an ordinary
bond. Unequal flags satisfy the single marked bond. Positions name
spatial neighbours, never times. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset

variable {n : ℕ}
abbrev Mask (n : ℕ) := Cube (Fin n)

def back (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1, by split <;> omega⟩

def ahead (i : Fin n) : Fin n :=
  ⟨if i.val+1 = n then 0 else i.val+1, by split <;> omega⟩

@[simp] theorem back_ahead (i : Fin n) : back (ahead i) = i := by
  ext
  by_cases h : i.val + 1 = n <;> simp [back, ahead, h]
  omega

@[simp] theorem ahead_back (i : Fin n) : ahead (back i) = i := by
  ext
  simp only [back, ahead]
  split_ifs <;> omega

theorem sep (h : 2 ≤ n) (i : Fin n) : back i ≠ i ∧ ahead i ≠ i := by
  simp only [back, ahead, ne_eq, Fin.ext_iff]
  split_ifs <;> omega

def bad (a : Mask n) (i : Fin n) : Bool :=
  if i.val = 0 then a i == a (back i) else a i != a (back i)

def faults (a : Mask n) : Finset (Fin n) := univ.filter fun i => bad a i

@[simp] theorem fault (a : Mask n) (i : Fin n) : i ∈ faults a ↔ bad a i = true := by
  simp [faults]

/-- A convenient coordinate system for the solutions, not used by the
bond tests. The cut immediately to the left of k is frustrated. -/
def stripe (b : Bool) (k : ℕ) : Mask n := fun i => if i.val < k then b else !b

theorem locate (b : Bool) (k i : Fin n) :
    bad (stripe b k.val) i = true ↔ i = k := by
  simp only [bad, stripe, back, Fin.ext_iff]
  cases b <;> split_ifs <;> simp_all <;> omega

theorem sole (b : Bool) (k : Fin n) : faults (stripe b k.val : Mask n) = {k} := by
  ext i
  simp [locate b k]

theorem continuation (v x y : Bool) (e : (x != v) = (y != v)) : x = y := by
  cases v <;> cases x <;> cases y <;> simp_all

theorem from_bonds [NeZero n] (a b : Mask n) (h : a 0 = b 0)
    (e : ∀ i : Fin n, 0 < i.val → bad a i = bad b i) : a = b := by
  have aux : ∀ (k : ℕ) (hk : k < n), a ⟨k,hk⟩ = b ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => h
    | succ k ih =>
      intro hk
      have t := e ⟨k+1,hk⟩ (by simp)
      simp only [bad, back, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at t
      rw [ih (by omega)] at t
      exact continuation _ _ _ t
  exact funext fun i => aux i.val i.isLt

theorem unavoidable [NeZero n] (a : Mask n) : 1 ≤ (faults a).card := by
  by_contra! h
  have e : faults a = ∅ := card_eq_zero.mp (by omega)
  have off (i : Fin n) : bad a i = false := by
    have := (fault a i).not.mp (by simp [e])
    simpa using this
  have same : a = fun _ => a 0 := by
    refine from_bonds _ _ rfl (fun i hi => ?_)
    rw [off]
    simp [bad, hi.ne']
  have t := off 0
  rw [same] at t
  simp [bad] at t

theorem shape [NeZero n] {a : Mask n} {k : Fin n} (h : faults a = {k}) :
    ∃ b : Bool, a = stripe b k.val := by
  refine ⟨if k.val = 0 then !a 0 else a 0, from_bonds _ _ ?_ ?_⟩
  · by_cases e : k.val = 0
    · simp [stripe, e]
    · simp [stripe, e, Nat.pos_of_ne_zero e]
  · intro i _
    apply Bool.eq_iff_iff.mpr
    rw [← fault, h, mem_singleton, locate _ k]

theorem unique_coords (b c : Bool) (k l : Fin n)
    (e : (stripe b k.val : Mask n) = stripe c l.val) : b = c ∧ k = l := by
  have eq := congrArg faults e
  rw [sole b k, sole c l, singleton_inj] at eq
  subst l
  have t := congrFun e k
  simpa [stripe] using t

end ClockNetwork.Resident.Ring
