import Init

/-!
# Exact counting behind a robust record bound

m readers cast votes. A world term touches at most k of them, with 2k < m.
Let D = m − 2k. The clipped ramp below represents D times the weight of a
label with n votes. Its endpoints in vote fractions are 1/2 and
τ = 3/4 − k/(2m). The bad event is that strictly more than D/4 votes
are wrong. All inequalities are integer inequalities, including at ties.

The calculations assume the ordinary vote count inequalities. They apply
pointwise to outcomes of disjoint tests. Turning the count bounds into a
complex phase observable, bounding its commutator, and averaging over a
quantum state are separate analytic steps.
-/

namespace ClockMajority

def width (m k : Nat) : Nat := m - 2*k
def ramp (m k n : Nat) : Nat := min (width m k) (4*n - 2*m)
def bad (m k n : Nat) : Prop := width m k < 4*(m - n)

/-- The pairwise count bound used below. -/
def Counts {T : Type} (m : Nat) (votes : T → Nat) : Prop :=
  ∀ a b, a ≠ b → votes a + votes b ≤ m

/-- A completion reinstates at most k votes of each label and is
consistent with a total of at most m votes. -/
def Completes {T : Type} (m k : Nat) (outside full : T → Nat) : Prop :=
  Counts m full ∧ ∀ a, outside a ≤ full a ∧ full a ≤ outside a + k

def Saturated {T : Type} (m k : Nat) (outside : T → Nat) : Prop :=
  ∃ a, ramp m k (outside a) = width m k

variable {T : Type} {m k n i j : Nat} {outside full : T → Nat}

theorem active_iff (h : 2*k < m) : 0 < ramp m k n ↔ m < 2*n := by
  unfold ramp width
  omega

theorem plateau_iff (h : 2*k < m) :
    ramp m k n = width m k ↔ 3*m ≤ 4*n + 2*k := by
  unfold ramp width
  omega

theorem ramp_change (lo : i ≤ j) (hi : j ≤ i + k) :
    ramp m k i ≤ ramp m k j ∧ ramp m k j ≤ ramp m k i + 4*k := by
  unfold ramp
  omega

theorem unique_active (c : Counts m full) {a b : T}
    (ha : 0 < ramp m k (full a)) (hb : 0 < ramp m k (full b)) : a = b := by
  apply Classical.byContradiction
  intro ne
  have h := c a b ne
  unfold ramp at ha hb
  omega

/-- The difference vector has support at most one and its only possible
nonzero component increases by at most 4k, in units of 1/D. -/
theorem completion_change (c : Completes m k outside full) (t : T) :
    ∃ a, (∀ b, b ≠ a → ramp m k (full b) = 0 ∧ ramp m k (outside b) = 0) ∧
      ramp m k (outside a) ≤ ramp m k (full a) ∧
      ramp m k (full a) ≤ ramp m k (outside a) + 4*k := by
  have change (b : T) := ramp_change (m := m) (c.2 b).1 (c.2 b).2
  by_cases someVote : ∃ a, 0 < ramp m k (full a)
  · obtain ⟨a, ha⟩ := someVote
    refine ⟨a, ?_, change a⟩
    intro b ne
    have no : ¬0 < ramp m k (full b) :=
      fun hb => ne (unique_active c.1 hb ha)
    have := change b
    omega
  · refine ⟨t, ?_, change t⟩
    intro b _
    have no : ¬0 < ramp m k (full b) := fun hb => someVote ⟨b, hb⟩
    have := change b
    omega

/-- When the outside votes saturate, reinstating any admissible set of
votes leaves the entire weight vector unchanged. -/
theorem frozen (h : 2*k < m) (c : Completes m k outside full)
    (sat : Saturated m k outside) (b : T) :
    ramp m k (full b) = ramp m k (outside b) := by
  obtain ⟨a, ha⟩ := sat
  have change (x : T) := ramp_change (m := m) (c.2 x).1 (c.2 x).2
  have fullA : ramp m k (full a) = width m k := by
    have ha' := (change a).1
    rw [ha] at ha'
    exact Nat.le_antisymm (Nat.min_le_left _ _) ha'
  by_cases eq : b = a
  · rw [eq, fullA, ha]
  · have pos : 0 < ramp m k (full a) := by rw [fullA]; unfold width; omega
    have no : ¬0 < ramp m k (full b) :=
      fun hb => eq (unique_active c.1 hb pos)
    have := change b
    omega

/-- Outside the bad event the correct label t is already on the
plateau even with all touched votes removed. -/
theorem outside_correct (h : 2*k < m) (c : Completes m k outside full)
    {t : T} (good : ¬bad m k (full t)) :
    ramp m k (outside t) = width m k := by
  apply (plateau_iff h).mpr
  have := (c.2 t).2
  unfold bad width at good
  omega

theorem unsaturated_implies_bad (h : 2*k < m) (c : Completes m k outside full)
    (unsat : ¬Saturated m k outside) (t : T) : bad m k (full t) := by
  exact Classical.byContradiction (fun good => unsat ⟨t, outside_correct h c good⟩)

/-- Upper bound on D times the loss of the real part from 1.
If t is the strict winner its phase cancels the phase of the clock.
Otherwise the real part may be as low as −1. -/
def loss (m k n : Nat) : Nat :=
  if m < 2*n then width m k - ramp m k n else 2 * width m k

/-- On the good event there is no loss, even at the event boundary. -/
theorem good_loss (h : 2*k < m) (good : ¬bad m k n) : loss m k n = 0 := by
  unfold bad width at good
  unfold loss ramp width
  split <;> omega

/-- Pointwise form of the bound by twice the tail probability. -/
theorem tail_loss (h : 2*k < m) {b : Nat} (hb : b = 0 ↔ ¬bad m k n) :
    loss m k n ≤ 2 * width m k * b := by
  by_cases good : ¬bad m k n
  · rw [good_loss h good]
    exact Nat.zero_le _
  · have pos : 1 ≤ b := by
      have nz : b ≠ 0 := fun eq => good (hb.mp eq)
      omega
    have bound : loss m k n ≤ 2 * width m k := by unfold loss; split <;> omega
    exact Nat.le_trans bound (Nat.le_mul_of_pos_right _ pos)

/-- Pointwise Markov bound for the tail indicator b. -/
theorem tail_count {b : Nat} (hb : b ≤ 1) (event : b = 1 → bad m k n) :
    width m k * b ≤ 4*(m - n) := by
  by_cases one : b = 1
  · rw [one, Nat.mul_one]
    exact Nat.le_of_lt (event one)
  · rw [show b = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le _

/-- Pointwise loss is at most four times the fraction of incorrect votes,
after multiplication by mD. -/
theorem average_loss (h : 2*k < m) :
    m * loss m k n ≤ 4*(m - n) * width m k := by
  unfold loss
  split
  next strict =>
    by_cases sat : 3*m ≤ 4*n + 2*k
    · rw [(plateau_iff h).mpr sat, Nat.sub_self, Nat.mul_zero]
      exact Nat.zero_le _
    · exact Nat.le_trans (Nat.mul_le_mul_left m (Nat.sub_le _ _))
        (Nat.mul_le_mul_right _ (by omega))
  next tied =>
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)

end ClockMajority
