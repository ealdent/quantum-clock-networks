import Init

/-!
The edges of a ring are labelled 1,...,n. Its paths from a marked root
are an empty path, the nonempty clockwise prefixes of 1,...,n-1 and the
nonempty counterclockwise prefixes of n,...,2. The relation R is the
proposed global ordering. It may be supplied by comparing numeric ranks.
We first bound the lengths of two sorted prefixes, then prove the exact
minimum number of unsorted paths by counting the sorted lengths.

We write n = m + 3 for the counting results. Thus m is exactly n - 3.
-/
namespace RingBound

abbrev Rel := Nat → Nat → Prop

def Linear (n : Nat) (R : Rel) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → ¬ R i i) ∧
  (∀ i j k, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → 1 ≤ k → k ≤ n →
    R i j → R j k → R i k) ∧
  (∀ i j, 1 ≤ i → i < j → j ≤ n → R i j ∨ R j i)

/-- The first a edges in increasing order. -/
def CW (R : Rel) (a : Nat) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ a → R i j

/-- The last b edges in decreasing order. The smaller label i satisfies
n < i+b, equivalently i > n-b when 0 ≤ b ≤ n. -/
def CC (n : Nat) (R : Rel) (b : Nat) : Prop :=
  ∀ i j, n < i + b → i < j → j ≤ n → R j i

variable {a b n m d : Nat} {R : Rel}

theorem overlap_bound (order : Linear n R) (la : a < n) (lb : b < n)
    (left : CW R a) (right : CC n R b) : a + b ≤ n + 1 := by
  cases a with
  | zero =>
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_of_lt lb) (Nat.le_succ n)
  | succ i =>
    rw [Nat.succ_add]
    apply Nat.succ_le_succ
    apply Nat.le_of_not_lt
    intro h
    have pos : 1 ≤ i := by
      cases i with
      | zero =>
        rw [Nat.zero_add] at h
        exact False.elim (Nat.lt_asymm lb h)
      | succ t => exact Nat.succ_pos t
    have ij := Nat.lt_succ_self i
    have top := Nat.le_of_lt la
    have xy := left i (i+1) pos ij (Nat.le_refl _)
    have yx := right i (i+1) h ij top
    have im := Nat.le_trans (Nat.le_succ i) top
    have jm := Nat.le_trans pos (Nat.le_succ i)
    exact (order.1 i pos im) (order.2.1 i (i+1) i pos im jm top pos im xy yx)

/-- Equivalently use an injective assignment of ranks on labels 1,...,n. -/
theorem rank_order (rank : Nat → Nat)
    (inj : ∀ i j, 1 ≤ i → i < j → j ≤ n → rank i ≠ rank j) :
    Linear n (fun i j => rank i < rank j) := by
  refine ⟨fun i _ _ => Nat.lt_irrefl (rank i), ?_, ?_⟩
  · exact fun _ _ _ _ _ _ _ _ _ => Nat.lt_trans
  · intro i j pos ij top
    rcases Nat.lt_trichotomy (rank i) (rank j) with h | h | h
    · exact Or.inl h
    · exact False.elim (inj i j pos ij top h)
    · exact Or.inr h

/-- Count the indices i in 1,...,k at which P holds. Empty is counted
separately as one universally sorted path. -/
inductive Count (P : Nat → Prop) : Nat → Nat → Prop where
  | start : Count P 0 0
  | hit {k t} : Count P k t → P (k+1) → Count P (k+1) (t+1)
  | miss {k t} : Count P k t → ¬ P (k+1) → Count P (k+1) t

variable {P : Nat → Prop}

theorem count_unique {k : Nat} (s : Count P n a) (t : Count P k b)
    (eq : n = k) : a = b := by
  induction s generalizing b k with
  | start =>
    cases t with
    | start => rfl
    | hit _ _ => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) eq)
    | miss _ _ => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) eq)
  | hit _ h ih =>
    cases t with
    | start => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) eq.symm)
    | hit ct _ => exact congrArg Nat.succ (ih ct (Nat.succ.inj eq))
    | miss _ no => exact False.elim (no (eq ▸ h))
  | miss _ no ih =>
    cases t with
    | start => exact False.elim (Nat.ne_of_lt (Nat.zero_lt_succ _) eq.symm)
    | hit _ h => exact False.elim (no (eq.symm ▸ h))
    | miss ct _ => exact ih ct (Nat.succ.inj eq)

theorem count_exists (test : ∀ k, P k ∨ ¬ P k) (n : Nat) :
    ∃ a, Count P n a := by
  induction n with
  | zero => exact ⟨0, .start⟩
  | succ k ih =>
    obtain ⟨t, ct⟩ := ih
    rcases test (k+1) with h | h
    · exact ⟨t+1, .hit ct h⟩
    · exact ⟨t, .miss ct h⟩

theorem count_prefix (zero : P 0)
    (smaller : ∀ i j, i ≤ j → P j → P i)
    (ct : Count P n a) : a ≤ n ∧ P a := by
  induction ct with
  | start => exact ⟨Nat.le_refl 0, zero⟩
  | hit _ h ih =>
    have le := Nat.succ_le_succ ih.1
    exact ⟨le, smaller _ _ le h⟩
  | miss _ _ ih => exact ⟨Nat.le_trans ih.1 (Nat.le_succ _), ih.2⟩

theorem count_initial (le : a ≤ n) (cut : ∀ i, i ≤ n → (P i ↔ i ≤ a)) :
    Count P n a := by
  induction n generalizing a with
  | zero =>
    have e := Nat.le_antisymm le (Nat.zero_le a)
    subst a
    exact .start
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le le with e | lt
    · subst a
      apply Count.hit
      · apply ih (Nat.le_refl k)
        intro i ik
        have it := Nat.le_trans ik (Nat.le_succ k)
        exact ⟨fun _ => ik, fun _ => (cut i it).mpr it⟩
      · exact (cut _ (Nat.le_refl _)).mpr (Nat.le_refl _)
    · apply Count.miss
      · exact ih (Nat.le_of_lt_succ lt) fun i ik => cut i (Nat.le_trans ik (Nat.le_succ k))
      · exact fun h => Nat.not_le_of_lt lt ((cut _ (Nat.le_refl _)).mp h)

/-- d failures in the complete uniform list of paths on n=m+3 edges. -/
def Bad (m : Nat) (R : Rel) (d : Nat) : Prop :=
  ∃ a b, Count (CW R) (m+2) a ∧ Count (CC (m+3) R) (m+2) b ∧
    d + (a + b) = (m+2) + (m+2)

theorem counted_bound (order : Linear (m+3) R)
    (cw : Count (CW R) (m+2) a) (cc : Count (CC (m+3) R) (m+2) b) :
    a + b ≤ (m+3) + 1 := by
  have lc : a ≤ m+2 ∧ CW R a := by
    apply count_prefix _ _ cw
    · intro i j _ ij top
      exact False.elim (Nat.not_lt_zero i (Nat.lt_of_lt_of_le ij top))
    · exact fun k t kt h i j pos ij top => h i j pos ij (Nat.le_trans top kt)
  have rc : b ≤ m+2 ∧ CC (m+3) R b := by
    apply count_prefix _ _ cc
    · intro i j low ij top
      exact False.elim (Nat.lt_asymm (Nat.lt_of_lt_of_le ij top) low)
    · intro k t kt h i j low ij top
      exact h i j (Nat.lt_of_lt_of_le low (Nat.add_le_add_left kt i)) ij top
  exact overlap_bound order (Nat.lt_succ_of_le lc.1) (Nat.lt_succ_of_le rc.1) lc.2 rc.2

private theorem arithmetic (m : Nat) : m + ((m+3)+1) = (m+2) + (m+2) := by
  rw [Nat.add_right_comm m 2 (m+2)]
  rfl

theorem bad_lower (order : Linear (m+3) R) (bad : Bad m R d) : m ≤ d := by
  obtain ⟨a, b, cw, cc, total⟩ := bad
  apply Nat.le_of_not_lt
  intro h
  have l := Nat.add_lt_add_right h (a+b)
  have u := Nat.add_le_add_left (counted_bound order cw cc) m
  have impossible := Nat.lt_of_lt_of_le l u
  rw [total, arithmetic] at impossible
  exact Nat.lt_irrefl _ impossible

/-- On 1,...,n this order is 1 first, then n,n-1,...,2. -/
def Witness (i j : Nat) : Prop := (i = 1 ∧ 1 < j) ∨ (1 < j ∧ j < i)

theorem witness_linear (n : Nat) : Linear n Witness := by
  constructor
  · intro i _ _ h
    rcases h with ⟨eq, gt⟩ | ⟨_, gt⟩
    · subst i
      exact Nat.lt_irrefl 1 gt
    · exact Nat.lt_irrefl i gt
  constructor
  · intro i j k _ _ _ _ _ _ ij jk
    rcases ij with ⟨i1, _⟩ | ⟨j1, ji⟩
    · exact Or.inl ⟨i1, jk.elim And.right And.left⟩
    · rcases jk with ⟨eq, _⟩ | ⟨k1, kj⟩
      · subst j
        exact False.elim (Nat.lt_irrefl _ j1)
      · exact Or.inr ⟨k1, Nat.lt_trans kj ji⟩
  · intro i j pos ij _
    rcases Nat.eq_or_lt_of_le pos with eq | lt
    · exact Or.inl (Or.inl ⟨eq.symm, Nat.lt_of_le_of_lt pos ij⟩)
    · exact Or.inr (Or.inr ⟨lt, ij⟩)

theorem witness_cw (a : Nat) : CW Witness a ↔ a ≤ 2 := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro high
    have bad := h 2 3 (by decide) (by decide) high
    rcases bad with ⟨eq, _⟩ | ⟨_, rev⟩
    · exact (show 2 ≠ 1 by decide) eq
    · exact (show ¬ 3 < 2 by decide) rev
  · intro h i j pos ij top
    have low : i ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le ij (Nat.le_trans top h))
    exact Or.inl ⟨Nat.le_antisymm low pos, Nat.lt_of_le_of_lt pos ij⟩

theorem witness_cc (h : b ≤ m+2) : CC (m+3) Witness b := by
  intro i j low ij _
  have t := Nat.lt_of_lt_of_le low (Nat.add_le_add_left h i)
  have v : 1 + (m+2) < i + (m+2) := by rw [Nat.add_comm 1]; exact t
  exact Or.inr ⟨Nat.lt_of_add_lt_add_right v, ij⟩

theorem witness_attains (m : Nat) : Bad m Witness m := by
  refine ⟨2, m+2, ?_, ?_, ?_⟩
  · exact count_initial (Nat.le_add_left 2 m) (fun i _ => witness_cw i)
  · exact count_initial (Nat.le_refl _) (fun _ h => ⟨fun _ => h, fun _ => witness_cc h⟩)
  · rw [Nat.add_comm 2 (m+2)]
    exact arithmetic m

theorem optimal (m : Nat) :
    (∀ r d, Linear (m+3) r → Bad m r d → m ≤ d) ∧
    (∃ r, Linear (m+3) r ∧ Bad m r m) :=
  ⟨fun _ _ => bad_lower, Witness, witness_linear _, witness_attains m⟩

/-- Uniform mass is the ratio of these counts. A single empty prefix
is added to the denominator. All prefix failures are nonempty. -/
theorem uniform_counts (m : Nat) :
    (m, (m+2) + (m+2) + 1) = ((m+3) - 3, 2 * (m+3) - 1) := by
  rw [Nat.two_mul, Nat.succ_add (m+2) (m+3)]
  rfl

#print axioms uniform_counts
#print axioms overlap_bound
#print axioms rank_order
#print axioms count_unique
#print axioms count_exists
#print axioms count_prefix
#print axioms count_initial
#print axioms counted_bound
#print axioms bad_lower
#print axioms witness_linear
#print axioms witness_cw
#print axioms witness_cc
#print axioms witness_attains
#print axioms optimal

end RingBound
