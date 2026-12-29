import SignalInfo.GMT.Weights
import SignalInfo.GMT.Logarithm
import SignalInfo.GMT.Graph
import SignalInfo.GMT.Normalize
import SignalInfo.GMT.Forward
import SignalInfo.GMT.Reverse
import SignalInfo.GMT.Optimum

/-! Paper V, Appendix A. The equivalences below are conditional
reductions. The independent proof of the optimum enters only at the end. -/
namespace SignalRead.GMT

open SignalInfo Matrix Finset

/-- Feasible Holevo values, allowing the finite output dimension to vary. -/
def values {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (c : Fin n → Fin n → ℝ) :
    Set ℝ :=
  {s | ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E)
      (R : Ensemble n E), obeys R c ∧ R.chi hp = s}

/-- Assertion (iv) as a least upper bound. Attainment is not assumed. -/
def OptimumFormula : Prop :=
  ∀ {n : ℕ} [NeZero n] {p : Fin n → ℝ} (hp : ∀ i, 0 < p i), ∑ i, p i = 1 →
    ∀ {c : Fin n → Fin n → ℝ}, (∀ i j, c i j = c j i) →
    (∀ i j, i ≠ j → 0 ≤ c i j) → (∀ i j, i ≠ j → c i j ≤ 1) →
    ∃ G ∈ Feasible p c, (∀ H ∈ Feasible p c, seriesEntropy H ≤ seriesEntropy G) ∧
      IsLUB (values hp c) (seriesEntropy G)

theorem attainmentIffFormula : SignalOptimum ↔ OptimumFormula := by
  constructor
  · intro hyp n _ p hp sp c sym lo hi
    obtain ⟨G,h,best,cap,x,u,_,ob,eq⟩ := hyp hp sp sym lo hi
    refine ⟨G,h,best,?_,?_⟩
    · rintro s ⟨E,_,_,_,R,r,rfl⟩
      exact cap E R r
    · intro s upper
      exact upper (show seriesEntropy G ∈ values hp c from
        ⟨Fin n,inferInstance,inferInstance,inferInstance,pureSignals u,ob,eq⟩)
  · intro hyp n _ p hp sp c sym lo hi
    obtain ⟨G,h,best,lub⟩ := hyp hp sp sym lo hi
    obtain ⟨x,u,_,gram,ob,eq⟩ := real_signals hp sp h
    refine ⟨G,h,best,?_,x,u,gram,ob,eq⟩
    intro E _ _ _ R r
    exact lub.1 (show R.chi hp ∈ values hp c from
      ⟨E,inferInstance,inferInstance,inferInstance,R,r,rfl⟩)

/-- (i) ↔ (ii), in graph weights and logarithms of density matrices. -/
theorem graphIffState : FiniteGMT ↔ StateBound :=
  ⟨fun g => stateCoordinates.mpr (graphToNormalized (toWeights g)),
   fun s => fromWeights (normalizedToGraph (stateCoordinates.mp s))⟩

/-- (ii) ↔ (iii), including singular ensemble states. -/
theorem stateIffEntropy : StateBound ↔ EntropyBound :=
  stateCoordinates.trans ⟨normalizedToEntropy, entropyToNormalized⟩

/-- (iii) ↔ (iv), including thresholds equal to one. -/
theorem entropyIffOptimum : EntropyBound ↔ OptimumFormula :=
  Iff.trans (show EntropyBound ↔ SignalOptimum from ⟨entropyToOptimum, optimumToEntropy⟩)
    attainmentIffFormula

/-- Equivalence of the universal families. -/
theorem finiteGraphDuality : FiniteGMT ↔ OptimumFormula :=
  graphIffState.trans (stateIffEntropy.trans entropyIffOptimum)

/-- Obtained from the existing finite mixed-state optimum. -/
theorem finiteTraceBound : FiniteGMT :=
  finiteGraphDuality.mpr (attainmentIffFormula.mp attained)

end SignalRead.GMT
