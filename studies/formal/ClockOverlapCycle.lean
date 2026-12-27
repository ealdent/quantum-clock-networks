import Formal.ClockOverlapContact

/-! Completeness of the local comparison graph. The two orientations
are derived from its support and exist at every allowed pair. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident
open Pair (Row)
open Resident.Ring (turn ahead back faults Mask Good bad)
variable {n : ℕ} {x : Word n} {r s : Row n}

theorem point (h : 2 ≤ n) {k : Fin n} (t : faults x.flags = {k}) :
    lift turn x = compareCell (k,none) x := by
  have d := (Ring.on_fault h _ _ t).1
  rw [Ring.link,if_pos ((Ring.gate_iff h t _).mpr (Or.inl rfl))] at d
  simp [lift,compareCell,d]

theorem ahead_one (h : 2 ≤ n) (t : Good x.flags) :
    localPair (x,lift turn x) (both turn (x,lift turn x)) := by
  obtain ⟨k,u⟩ := Finset.card_eq_one.mp t
  have v : faults (lift turn x).flags = {ahead k} := by
    ext j
    change j ∈ faults (turn x.flags) ↔ _
    rw [Ring.fault,Ring.turn_bad,← Ring.fault,u,Finset.mem_singleton,Finset.mem_singleton,
      Ring.before_iff]
  have p := point h (x := x) u
  exact ⟨k,ahead k,Or.inl rfl,Or.inl (by simp [p,compareCell,StillGround.flip]),
    p,point h v⟩

theorem complete (h : 2 ≤ n) (t : Admitted r) :
    Admitted (both turn r) ∧ localPair r (both turn r) := by
  obtain ⟨x,y⟩ := r
  obtain ⟨a,p⟩ := (possibilities h _ _).mp t
  have u : Good (lift turn x).flags := (Ring.count_turn x.flags).trans a
  rcases p with rfl|rfl
  · exact ⟨(possibilities h _ _).mpr ⟨u,Or.inl rfl⟩,ahead_one h a⟩
  · have b := ahead_one h (x := lift turn.symm x) (reverse_good a)
    rw [show lift turn (lift turn.symm x) = x from (lift turn).apply_symm_apply x] at b
    exact ⟨(possibilities h _ _).mpr ⟨u,Or.inr (((lift turn).apply_symm_apply x).trans
      ((lift turn).symm_apply_apply x).symm)⟩,swap _ _ b⟩

theorem behind (h : 2 ≤ n) (t : Admitted r) :
    Admitted (both turn.symm r) ∧ localPair (both turn.symm r) r := by
  have a : Admitted (both turn.symm r) := by
    obtain ⟨x,y⟩ := r
    obtain ⟨d,p⟩ := (possibilities h _ _).mp t
    refine (possibilities h _ _).mpr ⟨reverse_good d,?_⟩
    rcases p with rfl|rfl
    · exact Or.inl (((lift turn).symm_apply_apply x).trans ((lift turn).apply_symm_apply x).symm)
    · exact Or.inr rfl
  have b := (complete h a).2
  rw [show both turn (both turn.symm r) = r from (both turn).apply_symm_apply r] at b
  exact ⟨a,b⟩

theorem exactly (h : 2 ≤ n) (t : Admitted r) :
    Admitted s ∧ touch r s ↔ s = both turn r ∨ s = both turn.symm r := by
  constructor
  · rintro ⟨u,a|b⟩
    · exact forced h t u a
    rcases forced h u t b with k|k
    · exact Or.inr ((both turn).symm_apply_eq.mpr k).symm
    · exact Or.inl ((both turn.symm).symm_apply_eq.mpr k).symm
  · rintro (rfl|rfl)
    · exact ⟨(complete h t).1,Or.inl (complete h t).2⟩
    · exact ⟨(behind h t).1,Or.inr (behind h t).2⟩

/-- A local test, the absence of a component odd under one enabled
comparison, can impose these equalities without prescribing an order. -/
def Matches {X : Type} (f : Row n → X) := ∀ r s, Admitted r → Admitted s → touch r s → f r = f s

theorem either {X : Type} (h : 2 ≤ n) (f : Row n → X) :
    Matches f ↔ ∀ r, Admitted r → f r = f (both turn r) := by
  constructor
  · exact fun k _ t => k _ _ t (complete h t).1 (Or.inl (complete h t).2)
  · intro k x y t u b
    rcases (exactly h t).mp ⟨u,b⟩ with rfl|rfl
    · exact k _ t
    have d := k _ u
    rw [show both turn (both turn.symm x) = x from (both turn).apply_symm_apply x] at d
    exact d.symm

end ClockNetwork.Overlap.RingPair
