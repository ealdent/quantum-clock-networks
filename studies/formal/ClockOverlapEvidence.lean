import Formal.ClockOverlapOdds

/-! Infer the odds of a designated answer at one report from local
contacts. The labels of contacts are positions, with no chronology.
The data fix all single-report weights, unordered joint weights,
and optionally the ordered weights on selected contacts. -/
noncomputable section
namespace ClockNetwork.Overlap.Network
open Finset Classical
variable {V : Type} [Fintype V]

abbrev Table (V : Type) := V → V → ℝ

def row (K : Table V) (x : V) := ∑ y, K x y

def score (o : V) (yes : V → Prop) (K : Table V) :=
  ∑ y, if yes y then K o y else 0

def Nonneg (K : Table V) := ∀ i j, 0 ≤ K i j

/-- All tables have the same second marginal too, as a consequence. -/
structure Fits (B : Table V) (seen : V → V → Prop) (K : Table V) : Prop where
  pos : Nonneg K
  same : ∀ i, row K i = row B i
  pairs : ∀ i j, K i j + K j i = B i j + B j i
  test : ∀ i j, seen i j → K i j = B i j

def room (B : Table V) (seen : V → V → Prop) : Table V :=
  fun i j => if seen i j ∨ seen j i then 0 else B j i

def Skew (J : Table V) := ∀ i j, J i j = -J j i

structure Free (c J : Table V) : Prop where
  skew : Skew J
  zero : ∀ i, row J i = 0
  le : ∀ i j, J i j ≤ c i j

variable {B K J : Table V} {seen : V → V → Prop}

theorem second (t : Fits B seen K) (j : V) : ∑ i, K i j = ∑ i, B i j := by
  have e := sum_congr (s₁ := univ) rfl (fun i _ => t.pairs i j)
  rw [sum_add_distrib,sum_add_distrib,show ∑ i, K j i = ∑ i, B j i from t.same j] at e
  exact add_right_cancel e

omit [Fintype V] in
theorem room_nonneg (b : Nonneg B) (s : V → V → Prop) : Nonneg (room B s) := by
  intro i j
  unfold room
  split
  · exact le_rfl
  · exact b _ _

theorem diff (t : Fits B seen K) : Free (room B seen) (K-B) := by
  constructor
  · intro i j
    change K i j - B i j = -(K j i - B j i)
    linarith [t.pairs i j]
  · intro i
    simp only [row,Pi.sub_apply,sum_sub_distrib]
    exact sub_eq_zero.mpr (t.same i)
  · intro i j
    change K i j - B i j ≤ _
    unfold room
    split
    · rename_i e
      rcases e with e|e
      · rw [t.test i j e,sub_self]
      · linarith [t.test j i e,t.pairs i j]
    · linarith [t.pos j i,t.pairs i j]

theorem restore (a : Nonneg B) (f : Free (room B seen) J) : Fits B seen (B+J) := by
  have test (i j : V) (s : seen i j ∨ seen j i) : J i j = 0 := by
    have t := f.le i j
    have u := f.le j i
    rw [room,if_pos s] at t
    rw [room,if_pos s.symm] at u
    linarith [f.skew i j]
  constructor
  · intro i j
    change 0 ≤ B i j + J i j
    by_cases s : seen i j ∨ seen j i
    · rw [test _ _ s,add_zero]
      exact a _ _
    have u := f.le j i
    rw [room,if_neg (mt Or.symm s)] at u
    linarith [f.skew i j]
  · intro i
    simp only [row,Pi.add_apply,sum_add_distrib]
    exact add_eq_left.mpr (f.zero i)
  · intro i j
    simp only [Pi.add_apply]
    linarith [f.skew i j]
  · intro i j s
    simp [test i j (Or.inl s)]

theorem score_add (o : V) (yes : V → Prop) (B K : Table V) :
    score o yes (B+K) = score o yes B + score o yes K := by
  unfold score
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; split <;> simp

end ClockNetwork.Overlap.Network
