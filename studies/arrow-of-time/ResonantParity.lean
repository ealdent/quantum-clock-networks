import Std
/-!
Finite energy matching and the parity obstruction for any list
of positive integer frequencies. The two occupation strings share
the same frequency list. Code parity changes under the global X
flip precisely on an odd Hamming difference. Common scaling of
all frequencies by a positive integer does not affect the obstruction.
-/
namespace ResonantParity

structure Slot where
  freq : Nat
  left : Bool
  right : Bool

abbrev Support := List Slot

def charge (side : Slot → Bool) : Support → Nat
 | [] => 0
 | a :: rest => (if side a then a.freq else 0) + charge side rest

def count (side : Slot → Bool) : Support → Nat
 | [] => 0
 | a :: rest => (if side a then 1 else 0) + count side rest

def diff : Support → Nat
 | [] => 0
 | a :: rest => (if a.left = a.right then 0 else 1) + diff rest

def resonant (s : Support) := charge Slot.left s = charge Slot.right s

def oddWitness (s : Support) := resonant s ∧ diff s % 2 = 1

theorem parity (s : Support) :
    diff s % 2 = (count Slot.left s + count Slot.right s) % 2 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨w,l,r⟩
    cases l <;> cases r <;> simp [diff,count] <;> omega

/-- Parity criterion for a single matrix element in the reduced state. -/
theorem matrix_iff (s : Support) :
    oddWitness s ↔ resonant s ∧
      count Slot.left s % 2 ≠ count Slot.right s % 2 := by
  unfold oddWitness
  rw [parity]
  apply and_congr Iff.rfl
  rw [Nat.add_mod]
  omega

theorem charges_odd (s : Support) (side : Slot → Bool)
    (h : ∀ a ∈ s, a.freq % 2 = 1) :
    charge side s % 2 = count side s % 2 := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [charge,count]
    split <;> omega

theorem all_odd (s : Support) (h : ∀ a ∈ s, a.freq % 2 = 1) :
    ¬oddWitness s := by
  rw [matrix_iff]
  rintro ⟨hr,hd⟩
  exact hd (by rw [← charges_odd s _ h,← charges_odd s _ h,show
     charge Slot.left s = charge Slot.right s from hr])

def scale (d : Nat) (s : Support) : Support := s.map fun a => {a with freq := d*a.freq}

theorem scale_charge (s : Support) (d : Nat) (side : Slot → Bool)
    (stable : ∀ a, side {a with freq := d*a.freq} = side a) :
    charge side (scale d s) = d * charge side s := by
  induction s with
  | nil => simp [scale,charge]
  | cons a s ih =>
    change (if side {a with freq := d*a.freq} then d*a.freq else 0)
       + charge side (scale d s) = d * ((if side a then a.freq else 0) + charge side s)
    rw [stable, ih, Nat.mul_add]
    split <;> simp

theorem scale_diff (s : Support) (d : Nat) : diff (scale d s) = diff s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change (if a.left = a.right then 0 else 1) + diff (scale d s) = _
    rw [ih]; rfl

theorem scale_iff (s : Support) (d : Nat) (hd : 0 < d) :
    oddWitness (scale d s) ↔ oddWitness s := by
  unfold oddWitness resonant
  rw [scale_charge s d Slot.left (by intros; rfl),
      scale_charge s d Slot.right (by intros; rfl),scale_diff]
  exact and_congr (Nat.mul_right_inj (Nat.ne_of_gt hd)) Iff.rfl

def mixed (a b : Nat) : Support :=
  List.replicate b ⟨a,true,false⟩ ++ List.replicate a ⟨b,false,true⟩

theorem charge_append (s t : Support) (f : Slot → Bool) :
    charge f (s++t) = charge f s + charge f t := by
  induction s with
  | nil => simp [charge]
  | cons a s ih => simp [charge,ih,Nat.add_assoc]

theorem charge_rep (a : Slot) (n : Nat) (f : Slot → Bool) :
    charge f (List.replicate n a) = if f a then n*a.freq else 0 := by
  induction n with
  | zero => simp [charge]
  | succ n ih =>
    rw [List.replicate_succ,charge,ih]
    split <;> simp [Nat.succ_mul,Nat.add_comm]

theorem all_changed (s : Support) (h : ∀ a ∈ s, a.left ≠ a.right) :
    diff s = s.length := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have hn := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp [diff,ht,hn,Nat.add_comm]

/-- a copies of frequency b and b of a suffice if parities differ. -/
theorem opposite_parity (a b : Nat) (h : a % 2 ≠ b % 2) : oddWitness (mixed a b) := by
  constructor
  · simp [resonant,mixed,charge_append,charge_rep,Nat.mul_comm]
  · rw [all_changed]
    · simp [mixed]; omega
    · intro v hv
      simp [mixed,List.mem_replicate] at hv
      rcases hv with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp

theorem minimum_three (s : Support) (h : ∀ a ∈ s, 0 < a.freq)
    (hw : oddWitness s) : 3 ≤ diff s := by
  have d : diff s ≤ 1 →
    (charge Slot.left s = charge Slot.right s ↔ diff s = 0) := by
    clear hw
    induction s with
    | nil => simp [diff,charge]
    | cons a s ih =>
      have ha := h a (by simp)
      have hi := ih (fun b hb => h b (by simp [hb]))
      rcases a with ⟨w,l,r⟩
      cases l <;> cases r <;> simp [diff,charge] at * <;> omega
  obtain ⟨hr,hm⟩ := hw
  unfold resonant at hr
  omega

#print axioms parity
#print axioms matrix_iff
#print axioms charges_odd
#print axioms all_odd
#print axioms scale_charge
#print axioms scale_diff
#print axioms scale_iff
#print axioms charge_append
#print axioms charge_rep
#print axioms all_changed
#print axioms opposite_parity
#print axioms minimum_three
end ResonantParity
