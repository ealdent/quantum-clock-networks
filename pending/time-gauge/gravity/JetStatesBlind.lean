import JetStatesDegree

/-!
# Finite Gram data cannot decide whether there is a physical Hilbert vector

The two realizing probability laws are finitely supported. The statement
allows arbitrary finitely many probes on the cyclic domain in addition to
*all* normal words up to a prescribed total order.
-/
noncomputable section
namespace ADM.Quantum.JetStates.Cloud
open TorusSpace hiding field
open JetWard HalfFock.Moments MeasureTheory Polynomial
open scoped NNReal InnerProductSpace
set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1400000

variable (u : Interaction) (Λ : ℝ)

def HasVector (xs : List ℝ≥0) : Prop :=
  ∃ v : Half.Classification.sector (allMoments xs), v ≠ 0 ∧
    ∀ N p, ⟪v,realize u Λ (allMoments xs) (Hcyc u Λ N p)⟫_ℂ = 0

/-- Both maps are densely cyclic Hilbert realizations by
`realize_dense` and `realize_kinematic`. -/
structure Contrast (xs ys : List ℝ≥0) : Prop where
  left : HasVector u Λ xs
  right : ¬ HasVector u Λ ys
  positive : 0 < response (realize u Λ (allMoments xs))
  equal : response (realize u Λ (allMoments xs)) = response (realize u Λ (allMoments ys))
  leftKer : LinearMap.ker (realize u Λ (allMoments xs)) = defects u Λ
  rightKer : LinearMap.ker (realize u Λ (allMoments ys)) = defects u Λ

theorem matched (n : ℕ) :
    ∃ xs ys : List ℝ≥0, Contrast u Λ xs ys ∧
      ∀ p q : Cyclic u Λ, (test p q).natDegree ≤ n → gram xs p q = gram ys p q := by
  obtain ⟨xs,ys,hx,hy,hlen,hs⟩ := samples (n+1)
  have ha (p : ℂ[X]) (hp : p.natDegree ≤ n+1) :
      average (allMoments xs) p = average (allMoments ys) p := by
    rw [law_average,law_average,hlen,hs p hp]
  have hresp : response (realize u Λ (allMoments xs)) = response (realize u Λ (allMoments ys)) := by
    rw [(realize_represents u Λ _).mean (allMoments xs),
      (realize_represents u Λ _).mean (allMoments ys)]
    have e := ha (X^1) (by rw [natDegree_X_pow]; omega)
    rw [average_power,average_power] at e
    simp only [pow_one] at e
    exact Complex.ofReal_injective e
  refine ⟨xs,ys,⟨(law_vector u Λ xs).mpr hx,fun hv => hy ((law_vector u Λ ys).mp hv),
    law_response u Λ xs,hresp,law_kernel u Λ xs,law_kernel u Λ ys⟩,?_⟩
  intro p q hp
  rw [gram_eq,gram_eq,ha _ (hp.trans (Nat.le_succ n))]

/-- For every prescribed finite set of arbitrary Gram probes and any
prescribed finite word order, there is a pair agreeing on all those data. -/
theorem indistinguishable (n : ℕ) {s : Set (Cyclic u Λ × Cyclic u Λ)} (hs : s.Finite) :
    ∃ xs ys : List ℝ≥0, Contrast u Λ xs ys ∧
      (∀ p q : Cyclic u Λ, (p,q) ∈ s → gram xs p q = gram ys p q) ∧
      ∀ fs gs : List R, fs.length + gs.length ≤ 2*n →
        gram xs (cyclicWord u Λ fs) (cyclicWord u Λ gs) =
        gram ys (cyclicWord u Λ fs) (cyclicWord u Λ gs) := by
  obtain ⟨m,hm⟩ := (hs.image (fun z => (test z.1 z.2).natDegree)).bddAbove
  obtain ⟨xs,ys,hc,ha⟩ := matched u Λ (max m n)
  refine ⟨xs,ys,hc,fun p q hp => ha p q ?_,fun fs gs hfg => ha _ _ ?_⟩
  · exact (show (test p q).natDegree ≤ m from hm ⟨(p,q),hp,rfl⟩).trans (le_max_left _ _)
  · have hd := test_degree u Λ fs gs
    omega

#print axioms matched
#print axioms indistinguishable
end ADM.Quantum.JetStates.Cloud
