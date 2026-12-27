import Formal.ClockOverlapSymmetries

/-! Local optional comparisons of the complete pair. Both commute
with the full operator and fix every single ground vector, even
when the vector selects just one orientation. -/
noncomputable section
namespace ClockNetwork.Overlap.Pair
open Wire Resident
variable {n : ℕ} {i j k : Fin n}

def fixed (i j : Fin n) (U : Row n → Row n) :=
  (∀ f, (coupled i j).H (f ∘ U) = (coupled i j).H f ∘ U) ∧
  (∀ f, (coupled i j).Fit f → f ∘ U = f) ∧
  ∀ r, agree i j (U r).1 (U r).2 = agree i j r.1 r.2

theorem preserved (h : 2 ≤ n) (ne : i ≠ j) (a : k = i ∨ k = j) :
    fixed i j (optional i j k) := by
  refine ⟨?_,?_,?_⟩
  · intro f
    funext r
    have t : (coupled i j).cost (optional i j k r) = (coupled i j).cost r := by
      rw [optional]
      split
      · next e => exact unchanged_price h ne a r e
      · rfl
    simp only [Law.H,Function.comp_apply,t,Law.P,commutes]
  · intro f l
    funext r
    rw [Function.comp_apply,optional]
    split
    · exact l.2 _ _
    · rfl
  · intro r
    rw [optional]
    split
    · exact stays _ _ _ _
    · rfl

theorem same_input (h : 2 ≤ n) (ne : i ≠ j) {r : Row n} (t : penalty i j r = 0) :
    r.1.data = r.2.data ∧ r.1.source = r.2.source ∧ r.1.bit = r.2.bit := by
  obtain ⟨x,y⟩ := r
  rcases (local_constraint h ne x y).mp t with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩

theorem survives (h : 2 ≤ n) (ne : i ≠ j) {r : Row n} (t : penalty i j r = 0) (k : Fin n) :
    penalty i j (optional i j k r) = 0 ∧ (optional i j k r).1.data = r.1.data := by
  rw [optional,if_pos (enabled h ne _ t)]
  refine ⟨?_,rfl⟩
  obtain ⟨x,y⟩ := r
  rw [derived h ne] at t
  have u := compatible i j (k,none) x
  rcases t with t|t
  · subst y; exact (derived h ne _ _).mpr (Or.inl u)
  · have w := compatible i j (cross i j (k,none)) y
    rw [twice,← (lift _).symm_apply_eq.mp t] at w
    exact (derived h ne _ _).mpr (Or.inr ((lift _).symm_apply_eq.mpr w.symm))

/-- Exactly which of the two possible reports does the second bank
contain? Both the match and its indicator use only local interactions. -/
theorem role (h : 2 ≤ n) (ne : i ≠ j) {r : Row n} (t : penalty i j r = 0) :
    agree i j r.1 r.2 = true ↔ r.2 = lift (quarter i j) r.1 := by
  obtain ⟨x,y⟩ := r
  rcases (derived h ne x y).mp t with t|t
  · subst y; exact iff_of_true (positive ne x).1 rfl
  · subst y
    exact iff_of_false (by rw [(negative ne x).1]; decide) (Ne.symm (separate ne _))

end ClockNetwork.Overlap.Pair
