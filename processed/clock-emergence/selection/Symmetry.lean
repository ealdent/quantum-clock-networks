import Mathlib.Analysis.InnerProductSpace.PiL2

/-! What can be inferred equivariantly from a static family with full symbol symmetry? -/

namespace ClockSelection.Symmetry
variable {I : Type*} [DecidableEq I] {V : Type*}

theorem two_transitive {i j k l : I} (h : i ≠ j) (g : k ≠ l) :
    ∃ σ : Equiv.Perm I, σ i = k ∧ σ j = l := by
  let p := Equiv.swap i k
  have pi : p i = k := Equiv.swap_apply_left _ _
  have diff : k ≠ p j := by rw [← pi]; exact p.injective.ne h
  refine ⟨p.trans (Equiv.swap (p j) l), ?_, ?_⟩
  · simp only [Equiv.trans_apply, pi]
    exact Equiv.swap_apply_of_ne_of_ne diff g
  · exact Equiv.swap_apply_left _ _

theorem constant_off_diagonal (f : I → I → V)
    (hf : ∀ (σ : Equiv.Perm I) i j, f (σ i) (σ j) = f i j)
    {i j k l : I} (h : i ≠ j) (g : k ≠ l) : f i j = f k l := by
  obtain ⟨σ, e, d⟩ := two_transitive h g
  exact (hf σ i j).symm.trans (by rw [e, d])

theorem no_distinguished_neighbor (R : I → I → Prop)
    (inv : ∀ (σ : Equiv.Perm I) i j, R (σ i) (σ j) ↔ R i j)
    {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (yes : R i j) (no : ¬ R i k) : False := by
  exact no ((constant_off_diagonal R (fun σ x y => propext (inv σ x y)) ij ik) ▸ yes)

theorem no_asymmetric_order (R : I → I → Prop)
    (inv : ∀ (σ : Equiv.Perm I) i j, R (σ i) (σ j) ↔ R i j)
    (asym : ∀ i j, R i j → ¬ R j i) (i j : I) : ¬ R i j := by
  intro h
  apply asym i j h
  simpa using (inv (Equiv.swap i j) i j).mpr h

/-- Equality sensors and the replacement indexed by a have identical outcomes after
    simultaneous renaming. Each use of == is a local zero-energy condition. -/
def legal {K : Type*} (a i : I) (readers : K → I) (probe : Bool) : Prop :=
  (∀ k, readers k = i) ∧ probe = decide (i = a)

theorem replacements_invariant {K : Type*} (σ : Equiv.Perm I) (a i : I)
    (readers : K → I) (probe : Bool) :
    legal (σ a) (σ i) (σ ∘ readers) probe ↔ legal a i readers probe := by
  simp [legal]

theorem distinct_profiles {i j : I} (d : i ≠ j) :
    ∃ a : I, decide (i = a) ≠ decide (j = a) := by
  exact ⟨i, by simp [Ne.symm d]⟩

#print axioms replacements_invariant
#print axioms distinct_profiles
#print axioms constant_off_diagonal
#print axioms no_asymmetric_order
#print axioms no_distinguished_neighbor

end ClockSelection.Symmetry
