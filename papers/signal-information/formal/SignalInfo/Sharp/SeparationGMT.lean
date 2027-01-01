import SignalInfo.Sharp.Separation
import SignalInfo.Sharp.SupportPlanes
import SignalInfo.GMT.Equivalence

/-! A direct reduction of the inverse weighted problem to the graph trace
inequality by convex separation. The unconditional specialization at the
end records the provenance of the graph inequality in this development. -/
noncomputable section
namespace SignalRead.Sharp
open SignalInfo SignalLab Finset

variable {n : ℕ} {p : Fin n → ℝ} {s : ℝ} {w : Fin n → Fin n → ℝ}

/-- A single Gram matrix at the original prior improves both the linear
score and the entropy. It may depend on the weights. -/
theorem weightedGramViaGMT [NeZero n] (gmt : GMT.FiniteGMT)
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (hw : ∀ i j, i < j → 0 ≤ w i j)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E) :
    ∃ G ∈ programSet p (R.chi hp), weightedRoot w R ≤ gramObjective p w G :=
  weightedSeparation (gramObjective p w) (weightedHalfspace gmt hp sp hw R)

/-- The full weighted variational result directly from the finite graph
trace inequality. The proof does not invoke the overlap-floor optimum. -/
theorem weightedViaGMT [NeZero n] (gmt : GMT.FiniteGMT)
    (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (hw : ∀ i j, i < j → 0 ≤ w i j)
    (hs : 0 ≤ s) (top : s ≤ -(∑ i, p i * Real.log (p i))) :
    ∃ G ∈ programSet p s, seriesEntropy G = s ∧
      IsMaxOn (gramObjective p w) (programSet p s) G ∧
      (∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
        gram p x = toComplex G ∧ (pureSignals u).chi hp = s ∧
        weightedRoot w (pureSignals u) = gramObjective p w G) ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E),
        s ≤ R.chi hp → weightedRoot w R ≤ gramObjective p w G := by
  obtain ⟨H,h,best⟩ := (programCompact hp sp s).exists_isMaxOn ⟨_,diagonalProgram hp sp top⟩
    (gramObjective p w).continuous_of_finiteDimensional.continuousOn
  obtain ⟨G,g,v,m⟩ := exactLevel hp sp hs h
  have up : gramObjective p w H ≤ gramObjective p w G :=
    pairSumMono hw fun i j _ => div_le_div_of_nonneg_right (m i j) (Real.sqrt_nonneg _)
  have maxG : IsMaxOn (gramObjective p w) (programSet p s) G :=
    fun _ k => (best k).trans up
  refine ⟨G,⟨g,v.ge⟩,v,maxG,?_,?_⟩
  · obtain ⟨x,u,r,e,c,f⟩ := realizeNonnegative hp sp g
    refine ⟨x,u,r,e,c.trans v,?_⟩
    unfold weightedRoot
    simp only [f]
    rfl
  · intro E _ _ _ R hr
    obtain ⟨A,⟨a,c⟩,f⟩ := weightedGramViaGMT gmt hp sp hw R
    exact f.trans (maxG (show A ∈ programSet p s from ⟨a,hr.trans c⟩))

/-- The unconditional specialization uses the local proof of the graph
trace inequality, which itself uses the mixed overlap-floor optimum. -/
theorem weightedViaSeparation [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (hw : ∀ i j, i < j → 0 ≤ w i j)
    (hs : 0 ≤ s) (top : s ≤ -(∑ i, p i * Real.log (p i))) :
    ∃ G ∈ programSet p s, seriesEntropy G = s ∧
      IsMaxOn (gramObjective p w) (programSet p s) G ∧
      (∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
        gram p x = toComplex G ∧ (pureSignals u).chi hp = s ∧
        weightedRoot w (pureSignals u) = gramObjective p w G) ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E),
        s ≤ R.chi hp → weightedRoot w R ≤ gramObjective p w G :=
  weightedViaGMT GMT.finiteTraceBound hp sp hw hs top

end SignalRead.Sharp
