import Init

/-!
Integer version of a scalar witness. A histogram is a list of (defect count,
mass) pairs. Masses are arbitrary natural numbers, so clearing denominators
also covers rational distributions. The signed moment E[(-1/a)^K] = 0 is
an assumption, written after multiplication by total mass times a^(m+1).
No reduction from a quantum state to this moment is assumed proved here.
-/

namespace CycleWitness

abbrev Bin := Nat × Nat

def sum (f : Bin → Nat) : List Bin → Nat
  | [] => 0
  | b :: bs => f b + sum f bs

def zeroMass (b : Bin) : Nat := if b.1 = 0 then b.2 else 0

def plus (a m : Nat) (b : Bin) : Nat :=
  if b.1 % 2 = 0 then a ^ (m+1-b.1) * b.2 else 0

def minus (a m : Nat) (b : Bin) : Nat :=
  if b.1 % 2 = 0 then 0 else a ^ (m+1-b.1) * b.2

def momentZero (a m : Nat) (bs : List Bin) : Prop :=
  sum (plus a m) bs = sum (minus a m) bs

def left (a m : Nat) (b : Bin) : Nat :=
  minus a m b + a ^ m * ((a+1) * zeroMass b)

def right (a m : Nat) (b : Bin) : Nat :=
  plus a m b + a ^ m * b.2

-- Elementary arithmetic in Init, keeping every theorem axiom-free.
private theorem assoc (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add a, ih]

private theorem rising {a : Nat} (ha : 1 < a) (n : Nat) :
    a ^ n < a ^ (n+1) := by
  have pos : 0 < a := Nat.lt_trans Nat.zero_lt_one ha
  have h := Nat.mul_lt_mul_of_pos_left ha (Nat.pow_pos (n := n) pos)
  rw [Nat.mul_one] at h
  exact h

private theorem power {a i j : Nat} (ha : 1 < a) (h : i < j) :
    a ^ i < a ^ j := by
  change i+1 ≤ j at h
  induction h with
  | refl => exact rising ha _
  | step _ ih => exact Nat.lt_trans ih (rising ha _)

private theorem cancelAdd {x y z : Nat} (h : x + y ≤ x + z) : y ≤ z := by
  induction x with
  | zero =>
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [Nat.succ_add, Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

private theorem at_zero (a m p : Nat) :
    left a m (0,p) = right a m (0,p) := by
  change 0 + a ^ m * ((a+1) * p) = a ^ (m+1) * p + a ^ m * p
  rw [Nat.zero_add, Nat.succ_mul a, Nat.mul_add, Nat.pow_succ, assoc]

private theorem at_one (a m p : Nat) :
    left a m (1,p) = right a m (1,p) := by
  change a ^ m * p + a ^ m * ((a+1) * 0) = 0 + a ^ m * p
  rw [Nat.zero_add]
  rfl

private theorem zero_weight (a m k : Nat) :
    left a m (k,0) = right a m (k,0) := by
  unfold left right zeroMass plus minus
  split <;> split <;> rfl

/-- The per-bin inequality is strict on each positive-mass multidefect bin. -/
theorem strict_bin {a m k p : Nat} (ha : 1 < a) (hm : k ≤ m)
    (hk : 2 ≤ k) (hp : 0 < p) :
    left a m (k,p) < right a m (k,p) := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hk)
  | succ n =>
    have hn : 0 < n := Nat.le_of_succ_le_succ hk
    have em : m+1-(n+1) < m := by
      rw [Nat.succ_sub_succ]
      exact Nat.sub_lt_self hn (Nat.le_trans (Nat.le_succ n) hm)
    have hlt := Nat.mul_lt_mul_of_pos_right (power ha em) hp
    have low : minus a m (n+1,p) ≤ a ^ (m+1-(n+1)) * p := by
      unfold minus
      split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
    have high : a ^ m * p ≤ right a m (n+1,p) :=
      Nat.le_add_left _ _
    change minus a m (n+1,p) + a ^ m * ((a+1)*0) < _
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt low hlt) high

theorem bin_certificate {a m : Nat} (ha : 1 < a) (b : Bin) (hm : b.1 ≤ m) :
    left a m b ≤ right a m b ∧
    (left a m b = right a m b ↔ (2 ≤ b.1 → b.2 = 0)) := by
  rcases b with ⟨k,p⟩
  cases k with
  | zero =>
    have e := at_zero a m p
    exact ⟨Nat.le_of_eq e, fun _ hk => False.elim (Nat.not_succ_le_zero _ hk), fun _ => e⟩
  | succ k =>
    cases k with
    | zero =>
      have e := at_one a m p
      exact ⟨Nat.le_of_eq e, fun _ hk =>
        False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hk)), fun _ => e⟩
    | succ k =>
      cases Nat.eq_zero_or_pos p with
      | inl z =>
        subst p
        have e := zero_weight a m (k+2)
        exact ⟨Nat.le_of_eq e, fun _ _ => rfl, fun _ => e⟩
      | inr hp =>
        have hk : 2 ≤ k+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))
        have lt := strict_bin ha hm hk hp
        exact ⟨Nat.le_of_lt lt, fun eq => False.elim (Nat.ne_of_lt lt eq),
          fun hz => False.elim (Nat.ne_of_gt hp (hz hk))⟩

/-- Equality in the sum of the per-bin bounds is equivalent to
zero mass in every bin with two or more defects. -/
theorem sum_certificate {a m : Nat} (ha : 1 < a) (bs : List Bin)
    (valid : ∀ b ∈ bs, b.1 ≤ m) :
    sum (left a m) bs ≤ sum (right a m) bs ∧
    (sum (left a m) bs = sum (right a m) bs ↔
      ∀ b ∈ bs, 2 ≤ b.1 → b.2 = 0) := by
  induction bs with
  | nil =>
    refine ⟨Nat.le_refl _, ?_, fun _ => rfl⟩
    intro _ b hb
    cases hb
  | cons b bs ih =>
    obtain ⟨vb, vs⟩ := List.forall_mem_cons.mp valid
    obtain ⟨bh, be⟩ := bin_certificate ha b vb
    obtain ⟨sh, se⟩ := ih vs
    refine ⟨Nat.add_le_add bh sh, ?_, ?_⟩
    · intro e
      refine List.forall_mem_cons.mpr ?_
      constructor
      · refine be.mp ?_
        cases Nat.eq_or_lt_of_le bh with
        | inl eq => exact eq
        | inr lt =>
          exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le lt sh) e)
      · refine se.mp ?_
        cases Nat.eq_or_lt_of_le sh with
        | inl eq => exact eq
        | inr lt =>
          exact False.elim (Nat.ne_of_lt (Nat.add_lt_add_of_le_of_lt bh lt) e)
    · intro h
      obtain ⟨hb, hbs⟩ := List.forall_mem_cons.mp h
      change left a m b + sum (left a m) bs = right a m b + sum (right a m) bs
      rw [be.mpr hb, se.mpr hbs]

private theorem left_identity (a m : Nat) (bs : List Bin) :
    sum (left a m) bs = sum (minus a m) bs + a ^ m * ((a+1) * sum zeroMass bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change minus a m b + a ^ m * ((a+1) * zeroMass b) + sum (left a m) bs =
      minus a m b + sum (minus a m) bs + a ^ m * ((a+1) * (zeroMass b + sum zeroMass bs))
    rw [ih, Nat.mul_add (a+1), Nat.mul_add (a^m), Nat.add_add_add_comm]

private theorem right_identity (a m : Nat) (bs : List Bin) :
    sum (right a m) bs = sum (plus a m) bs + a ^ m * sum Prod.snd bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change plus a m b + a ^ m * b.2 + sum (right a m) bs =
      plus a m b + sum (plus a m) bs + a ^ m * (b.2 + sum Prod.snd bs)
    rw [ih, Nat.mul_add, Nat.add_add_add_comm]

/-- Main rigidity certificate. For a = d² − 1 > 1 and K ∈ {0,…,m},
a vanishing signed moment implies (a+1) Pr[K=0] ≤ 1, with equality
exactly when K ≤ 1 almost surely. The integer version does not divide by
the total mass and hence also covers the all-zero histogram. -/
theorem moment_rigidity {a m : Nat} (ha : 1 < a) (bs : List Bin)
    (valid : ∀ b ∈ bs, b.1 ≤ m) (balance : momentZero a m bs) :
    (a+1) * sum zeroMass bs ≤ sum Prod.snd bs ∧
    ((a+1) * sum zeroMass bs = sum Prod.snd bs ↔
      ∀ b ∈ bs, 2 ≤ b.1 → b.2 = 0) := by
  obtain ⟨bound, tight⟩ := sum_certificate ha bs valid
  unfold momentZero at balance
  rw [left_identity, right_identity, balance] at bound tight
  have hpow := Nat.pow_pos (n := m) (Nat.lt_trans Nat.zero_lt_one ha)
  refine ⟨Nat.le_of_mul_le_mul_left (cancelAdd bound) hpow, ?_, ?_⟩
  · intro e
    apply tight.mp
    rw [e]
  · intro h
    have same := tight.mpr h
    exact Nat.eq_of_mul_eq_mul_left hpow
      (Nat.le_antisymm (cancelAdd (Nat.le_of_eq same)) (cancelAdd (Nat.le_of_eq same.symm)))

/-- The bound is sharp. A zero-defect bin of mass 1 and a one-defect
bin of mass a achieve it whenever at least one link is present. -/
theorem attains (a m : Nat) :
    momentZero a m [(0,1),(1,a)] ∧
    (a+1) * sum zeroMass [(0,1),(1,a)] = sum Prod.snd [(0,1),(1,a)] := by
  constructor
  · change a ^ (m+1) * 1 + (0+0) = 0 + (a ^ m * a + 0)
    rw [Nat.mul_one, Nat.pow_succ, Nat.zero_add, Nat.zero_add]
  · change (a+1) * 1 = 1 + a
    rw [Nat.mul_one, Nat.add_comm]

#print axioms strict_bin
#print axioms bin_certificate
#print axioms sum_certificate
#print axioms moment_rigidity
#print axioms attains

end CycleWitness
