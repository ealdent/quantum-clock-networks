import Formal.ClockResidentMask

/-! A contact compares flags on either side of one cell. It can only
exchange a satisfied and an unsatisfied bond. The connected component
with one unsatisfied bond will be derived, not supplied as a tape. -/
noncomputable section
namespace ClockNetwork.Resident.Ring
open StillGround Finset

variable {n : ℕ}

def Good (a : Mask n) := (faults a).card = 1
def gate (a : Mask n) (i : Fin n) : Bool := bad a i != bad a (ahead i)

def link (i : Fin n) (a : Mask n) : Mask n :=
  if gate a i then StillGround.flip i a else a

theorem before_iff (i j : Fin n) : back j = i ↔ j = ahead i :=
  ⟨fun h => by rw [← h, ahead_back],fun h => by rw [h, back_ahead]⟩

theorem flip_fault (h : 2 ≤ n) (i j : Fin n) (a : Mask n) :
    bad (StillGround.flip i a) j =
      if j = i ∨ j = ahead i then !bad a j else bad a j := by
  have ne := (sep h i).2
  simp only [bad, StillGround.flip, before_iff]
  by_cases e : j = i
  · subst j
    simp only [if_true, Ne.symm ne, if_false, true_or]
    cases a i <;> cases a (back i) <;> split <;> rfl
  by_cases f : j = ahead i
  · simp only [f, if_true, or_true]
    cases a (ahead i) <;> cases a (back (ahead i)) <;> split <;> rfl
  · simp [e,f]

theorem gate_flip (h : 2 ≤ n) (i : Fin n) (a : Mask n) :
    gate (StillGround.flip i a) i = gate a i := by
  simp [gate, flip_fault h]

@[simp] theorem reverse (h : 2 ≤ n) (i : Fin n) (a : Mask n) :
    link i (link i a) = a := by
  cases e : gate a i <;> simp [link,e,gate_flip h]

theorem exchange (h : 2 ≤ n) (i : Fin n) (a : Mask n) (hi : gate a i = true)
    (j : Fin n) : bad (link i a) j = bad a (Equiv.swap i (ahead i) j) := by
  rw [link, if_pos hi, flip_fault h]
  unfold gate at hi
  by_cases e : j = i
  · subst j
    simp only [true_or, if_true, Equiv.swap_apply_left]
    cases u : bad a i <;> cases v : bad a (ahead i) <;> simp_all
  by_cases f : j = ahead i
  · subst j
    simp only [or_true, if_true, Equiv.swap_apply_right]
    cases u : bad a i <;> cases v : bad a (ahead i) <;> simp_all
  · simp [e,f,Equiv.swap_apply_of_ne_of_ne e f]

theorem preserves (h : 2 ≤ n) (i : Fin n) (a : Mask n) :
    (faults (link i a)).card = (faults a).card := by
  by_cases e : gate a i = true
  · simp only [faults, card_filter, exchange h i a e]
    exact Equiv.sum_comp (Equiv.swap i (ahead i)) (fun j => if bad a j then 1 else 0)
  · simp [link,e]

theorem gate_iff (h : 2 ≤ n) {a : Mask n} {k : Fin n} (d : faults a = {k}) (i : Fin n) :
    gate a i = true ↔ i = k ∨ i = back k := by
  have e (j : Fin n) : bad a j = true ↔ j = k := by rw [← fault, d, mem_singleton]
  have r : ahead i = k ↔ i = back k := by rw [eq_comm, ← before_iff, eq_comm]
  by_cases x : i = k
  · subst i
    have t : bad a (ahead k) = false := by simpa using (e _).not.mpr (sep h k).2
    simp [gate,t,e]
  · have t : bad a i = false := by simpa using (e _).not.mpr x
    simp [gate,t,e,r,x]

theorem stripe_gate (h : 2 ≤ n) (b : Bool) (k : Fin n) :
    gate (stripe b k.val) k = true := (gate_iff h (sole b k) _).mpr (Or.inl rfl)

theorem flip_stripe (b : Bool) (k : Fin n) :
    StillGround.flip k (stripe b k.val) = stripe b (k.val+1) := by
  funext j
  simp only [StillGround.flip, stripe, Fin.ext_iff]
  split_ifs <;> first | rfl | omega | simp_all

theorem stride (h : 2 ≤ n) (b : Bool) (k : Fin n) :
    link k (stripe b k.val) = stripe b (k.val+1) := by
  rw [link, if_pos (stripe_gate h b k), flip_stripe]

theorem end_eq (b : Bool) :
    (stripe b n : Mask n) = stripe (!b) 0 := by
  funext i
  simp [stripe]

theorem full_path {X : Type*} (h : 2 ≤ n) (f : Mask n → X)
    (hf : ∀ i a, f (link i a) = f a) (b : Bool) (k : ℕ) (hk : k ≤ n) :
    f (stripe b k) = f (stripe b 0) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have step := hf ⟨j, by omega⟩ (stripe b j)
    rw [stride h b ⟨j,by omega⟩] at step
    exact step.trans (ih (by omega))

theorem connected [NeZero n] {X : Type*} (h : 2 ≤ n) (f : Mask n → X)
    (hf : ∀ i a, f (link i a) = f a) (a : Mask n) (ha : Good a) :
    f a = f (stripe true 0) := by
  obtain ⟨k,hk⟩ := card_eq_one.mp ha
  obtain ⟨b,rfl⟩ := shape hk
  rw [full_path h f hf b k.val k.isLt.le]
  cases b
  · have e := full_path h f hf true n le_rfl
    rwa [end_eq] at e
  · rfl

end ClockNetwork.Resident.Ring
