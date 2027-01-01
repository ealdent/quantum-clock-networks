import GowdyBitsBase

/-! # Extension of arbitrary consistent binary prefix probabilities -/

noncomputable section
namespace ADM.Gowdy.Bits
open MeasureTheory Set
open Binary (append)

variable (p : ∀ n : ℕ, (Fin n → Bool) → ℝ)
  (hp : ∀ n e, 0 ≤ p n e) (h0 : ∀ e, p 0 e = 1)
  (hs : ∀ n e, p (n+1) (append false e) + p (n+1) (append true e) = p n e)

include hp h0 hs in
theorem law_prefix (n : ℕ) (S : Finset (Fin n → Bool)) :
    (law p).real {ω | Bits.prefix n ω ∈ S} = ∑ e ∈ S, p n e := by
  let A := fun e : Fin n → Bool => {ω | Bits.prefix n ω = e}
  have hd : (↑S : Set (Fin n → Bool)).PairwiseDisjoint A := by
    intro e _ f _ h
    exact disjoint_left.mpr fun _ he hf => h ((Eq.symm he).trans hf)
  have hm (e : Fin n → Bool) (_ : e ∈ S) : MeasurableSet (A e) :=
    (measurableSet_singleton e).preimage (prefix_measurable n)
  have ha : {ω | Bits.prefix n ω ∈ S} = ⋃ e ∈ S, A e := by
    ext ω
    simp [A]
  rw [ha, measureReal_biUnion_finset hd hm]
  exact Finset.sum_congr rfl fun e _ => law_single p hp h0 hs n e

include hp h0 hs in
/-- One probability measure realizes all the finite experiments simultaneously.
The hypotheses allow arbitrary dependence among the bits. -/
theorem exists_law :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧
      ∀ n (S : Finset (Fin n → Bool)), μ.real {ω | Bits.prefix n ω ∈ S} = ∑ e ∈ S, p n e :=
  ⟨law p, law_prob p, law_prefix p hp h0 hs⟩

#print axioms law_prefix
#print axioms exists_law

end ADM.Gowdy.Bits
