import ClockFlow.Constraint

/-! An orientation on unordered contacts. No sorted list is part of Scores. -/
noncomputable section
namespace ClockFlow

variable {P : Type*} {K : Matrix P P ℂ} {c : ℂ}

/-- Plus in row i means j is on the other side of i from the cut. -/
structure Scores (K : Matrix P P ℂ) (c : ℂ) : Prop where
  nonzero : c ≠ 0
  diag : ∀ i, K i i = 0
  skew : ∀ i j, K i j = -K j i
  split : ∀ i j, i ≠ j → K i j = c ∨ K j i = c

def NoTriangle (K : Matrix P P ℂ) (c : ℂ) : Prop :=
  ∀ i j k, K i j = c → K j k = c → K k i = c → False

/-- A listing of every site whose earlier-later entries have a common value. -/
structure Line (K : Matrix P P ℂ) (c : ℂ) (l : List P) : Prop where
  nodup : l.Nodup
  covers : ∀ i, i ∈ l
  diag : ∀ i, K i i = 0
  pairs : l.Pairwise (fun i j => K i j = c ∧ K j i = -c)

theorem Scores.ne (s : Scores K c) {i j : P} (h : K i j = c) : i ≠ j := by
  rintro rfl
  exact s.nonzero (h.symm.trans (s.diag i))

theorem Scores.asymm (s : Scores K c) {i j : P} (h : K i j = c) :
    K j i ≠ c := by
  rw [s.skew j i, h]
  intro e
  apply s.nonzero
  linear_combination -e / 2

theorem Scores.total (s : Scores K c) (hn : NoTriangle K c) :
    IsStrictTotalOrder P (fun i j => K i j = c) where
  irrefl i h := s.ne h rfl
  trichotomous i j := by
    by_cases e : i = j
    · exact Or.inr (Or.inl e)
    exact (s.split i j e).imp_right Or.inr
  trans i j k hij hjk := by
    have ne : i ≠ k := by
      rintro rfl
      exact s.asymm hij hjk
    exact (s.split i k ne).resolve_right (hn i j k hij hjk)

theorem Scores.line [Fintype P] (s : Scores K c) (hn : NoTriangle K c) :
    ∃ l, Line K c l := by
  classical
  let r := fun i j => K i j = c
  letI : IsStrictTotalOrder P r := s.total hn
  letI : LinearOrder P := linearOrderOfSTO r
  refine ⟨Finset.univ.sort (· ≤ ·), Finset.sort_nodup _ _, fun i => ?_, s.diag, ?_⟩
  · exact (Finset.mem_sort _).mpr (Finset.mem_univ i)
  · have h : (Finset.univ.sort (· ≤ ·) : List P).Pairwise r :=
      Finset.sort_sorted_lt _
    apply h.imp
    intro i j hij
    have e : K i j = c := hij
    exact ⟨e, by rw [s.skew j i, e]⟩

/-- Any fourth vertex sees two edges of the same kind. We only need this
when a cyclic triple already exists. -/
theorem Scores.transitive_three (s : Scores K c) {i j k d : P}
    (hi : K i j = c) (hj : K j k = c) (hk : K k i = c)
    (di : d ≠ i) (dj : d ≠ j) (dk : d ≠ k) :
    ∃ a b e, K a b = c ∧ K b e = c ∧ K a e = c := by
  rcases s.split d i di with h | h
  · rcases s.split d j dj with f | f
    · exact ⟨d,i,j,h,hi,f⟩
    rcases s.split d k dk with g | g
    · exact ⟨d,k,i,g,hk,h⟩
    · exact ⟨j,k,d,hj,g,f⟩
  · rcases s.split d j dj with f | f
    · rcases s.split d k dk with g | g
      · exact ⟨d,j,k,f,hj,g⟩
      · exact ⟨k,i,d,hk,h,g⟩
    exact ⟨i,j,d,hi,f,h⟩

theorem fourth [Fintype P] (hn : 4 ≤ Fintype.card P) (i j k : P) :
    ∃ d, d ≠ i ∧ d ≠ j ∧ d ≠ k := by
  classical
  by_contra! bad
  have h : (Finset.univ : Finset P) ⊆ {i,j,k} := by
    intro d _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr fun hi => or_iff_not_imp_left.mpr (bad d hi)
  have b := Finset.card_le_card h
  rw [Finset.card_univ] at b
  have e := Finset.card_insert_le i ({j,k} : Finset P)
  have f := Finset.card_insert_le j ({k} : Finset P)
  rw [Finset.card_singleton] at f
  omega

end ClockFlow
