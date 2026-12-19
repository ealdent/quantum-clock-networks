import Init

/-!
Two-port consequences of the latest-site test on a path or ring.

A site has ports false (left) and true (right). A nonzero two-site
monomial touches the right port at i and the left port at j. Strict
ranking is intended in the application. The premise below also
constrains ties. Sites 0,...,n give n links along the path.

This verifies order combinatorics only. It does not construct operators
or prove that a physical instrument obeys a Choi response law.
-/
namespace BellPath

def edge (rank : Nat → Nat) (input : Nat → Bool) (i j : Nat) : Prop :=
  (rank j ≤ rank i → input i = true) ∧
  (rank i ≤ rank j → input j = false)

def path (n : Nat) (rank : Nat → Nat) (input : Nat → Bool) :=
  ∀ i, i < n → edge rank input i (i+1)

variable {n : Nat} {rank : Nat → Nat} {input : Nat → Bool}

-- A single marker on the free left port forces the entire path.
theorem marked_forces (links : path n rank input) (marker : input 0 = false) :
    (∀ i, i ≤ n → input i = false) ∧
    (∀ i, i < n → rank i < rank (i+1)) := by
  have step : ∀ i, i < n → input i = false → rank i < rank (i+1) := by
    intro i hi h
    apply Nat.lt_of_not_ge
    intro bad
    have impossible := h.symm.trans ((links i hi).1 bad)
    contradiction
  have allLeft : ∀ i, i ≤ n → input i = false := by
    intro i hi
    induction i with
    | zero => exact marker
    | succ i ih =>
      exact (links i hi).2 (Nat.le_of_lt (step i hi (ih (Nat.le_of_lt hi))))
  exact ⟨allLeft, fun i hi => step i hi (allLeft i (Nat.le_of_lt hi))⟩

theorem increasing_suffices (incr : ∀ i, i < n → rank i < rank (i+1)) :
    path n rank (fun _ => false) := by
  intro i hi
  exact ⟨fun h => False.elim ((Nat.not_le.mpr (incr i hi)) h), fun _ => rfl⟩

theorem marked_exact :
    (∃ input, path n rank input ∧ input 0 = false) ↔
    ∀ i, i < n → rank i < rank (i+1) := by
  constructor
  · rintro ⟨_,links,marker⟩
    exact (marked_forces links marker).2
  · exact fun h => ⟨_, increasing_suffices h, rfl⟩

-- Unmarked paths allow exactly the rankings with no interior peak.
theorem unmarked_exact :
    (∃ input, path n rank input) ↔
    ∀ i, i+1 < n → ¬(rank i ≤ rank (i+1) ∧ rank (i+2) ≤ rank (i+1)) := by
  constructor
  · rintro ⟨input,links⟩ i hi ⟨l,r⟩
    have impossible :=
      ((links i (Nat.lt_trans (Nat.lt_succ_self i) hi)).2 l).symm.trans
        ((links (i+1) hi).1 r)
    contradiction
  · intro noPeak
    refine ⟨fun j => decide (j < n ∧ rank (j+1) ≤ rank j), ?_⟩
    intro i hi
    constructor
    · exact fun h => decide_eq_true ⟨hi,h⟩
    · intro l
      exact decide_eq_false (fun ⟨interior,r⟩ => noPeak i interior ⟨l,r⟩)

theorem ring_impossible (links : path n rank input) (last : edge rank input n 0) :
    False := by
  have peak : ∃ j, j ≤ n ∧ ∀ i, i ≤ n → rank i ≤ rank j := by
    clear links last
    induction n with
    | zero =>
      exact ⟨0, Nat.le_refl _, fun i hi => by rw [Nat.eq_zero_of_le_zero hi]; exact Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨j, hj, bound⟩ := ih
      rcases Nat.le_total (rank j) (rank (n+1)) with h|h
      · refine ⟨n+1, Nat.le_refl _, ?_⟩
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with eq|lt
        · rw [eq]; exact Nat.le_refl _
        · exact Nat.le_trans (bound i (Nat.le_of_lt_succ lt)) h
      · refine ⟨j, Nat.le_succ_of_le hj, ?_⟩
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with eq|lt
        · rw [eq]; exact h
        · exact bound i (Nat.le_of_lt_succ lt)
  obtain ⟨j,hj,bound⟩ := peak
  have left : input j = false := by
    cases j with
    | zero => exact last.2 (bound n (Nat.le_refl _))
    | succ i => exact (links i hj).2 (bound i (Nat.le_of_lt hj))
  have right : input j = true := by
    rcases Nat.eq_or_lt_of_le hj with eq|lt
    · subst j
      exact last.1 (bound 0 (Nat.zero_le _))
    · exact (links j lt).1 (bound (j+1) lt)
  have impossible := left.symm.trans right
  contradiction

#print axioms marked_exact
#print axioms unmarked_exact
#print axioms ring_impossible
end BellPath
