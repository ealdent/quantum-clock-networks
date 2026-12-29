import SignalInfo.Extension.ExactValue

noncomputable section
namespace SignalRead.Extension
open SignalRead.GMT Filter Topology SignalInfo.BlockDomination
open SignalInfo SignalLab Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {n d : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}
  {G : RMat (Fin n)} {M : CMat (Fin n)}

variable [NeZero n] {J : Fin n → Fin n → Prop}

/-- Complementary slackness suffices for optimality. -/
theorem certify (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (g : G ∈ Feasible p c) (pd : G.PosDef)
    (off : Off (matLog g.1.isHermitian))
    (tight : ∀ i j, i ≠ j → matLog g.1.isHermitian i j *
      (G i j - Real.sqrt (p i * p j) * c i j) = 0) :
    ∀ A ∈ Feasible p c, seriesEntropy A ≤ seriesEntropy G := by
  intro A a
  obtain ⟨x,u,_,e,f⟩ := realize_bound hp sp a
  rw [← e,← exact_price g sp pd.eigenvalues_pos tight]
  exact pure_bound (matLog_isHermitian _) off hp sp x u f

/-- Corollary 1, including attainment across all finite dimensions. -/
theorem exactPairs (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ A ∈ Feasible p c, seriesEntropy A ≤ seriesEntropy G)
    (h : (planValues hp c J).Nonempty) :
    sSup (planValues hp c J) = seriesEntropy G ↔
      ∀ i j, i ≠ j → J i j → G i j = Real.sqrt (p i*p j)*c i j := by
  obtain ⟨pd,off,tight,nn⟩ := maximizer_kkt hp sp sym lt g best
  have a := planMax hp h
  constructor
  · intro e
    obtain ⟨x,u,v⟩ := planReduce hp a.1
    have o : obeys (pureSignals u.1) c := fun i j l => by
      rw [pure_root]; exact u.2.1 i j l
    have k := necessary hp sp sym lt g best _ o ((pure_chi u.1 hp).trans (v.trans e))
    intro i j l b
    rw [← optimalFidelity nn k i j,pure_root,u.2.2 i j l b]
  obtain ⟨x,u,m,v,f⟩ := realize_bound hp sp g
  intro b
  apply le_antisymm
  · obtain ⟨y,r,t⟩ := planReduce hp a.1
    rw [← t,← exact_price g sp pd tight]
    exact pure_bound (matLog_isHermitian _) off hp sp y r.1 r.2.1
  refine a.2 ⟨n,x,⟨u,f,?_⟩,v⟩
  intro i j l w
  apply mul_left_cancel₀ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne'
  rw [closeness,← gram_norm hp,m,toComplex,Matrix.map_apply,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (nn i j),b i j l w]

theorem allPairs (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    (sym : ∀ i j, c i j = c j i) (lt : ∀ i j, i ≠ j → c i j < 1)
    (g : G ∈ Feasible p c) (best : ∀ A ∈ Feasible p c, seriesEntropy A ≤ seriesEntropy G)
    (h : (planValues hp c (fun _ _ => True)).Nonempty)
    {R : RMat (Fin n)} (a : ∀ i, R i i = p i)
    (b : ∀ i j, i ≠ j → R i j = Real.sqrt (p i*p j)*c i j) :
    sSup (planValues hp c (fun _ _ => True)) = seriesEntropy G ↔
      ∃ t : R.PosDef, Off (matLog t.isHermitian) := by
  constructor
  · intro e
    have k := (exactPairs hp sp sym lt g best h).mp e
    have f : R = G := by
      ext i j
      by_cases l : i = j
      · subst j; rw [a,g.2.1]
      rw [b i j l,k i j l trivial]
    subst R
    obtain ⟨pd,off,_⟩ := maximizer_kkt hp sp sym lt g best
    exact ⟨g.1.isHermitian.posDef_iff_eigenvalues_pos.mpr pd,off⟩
  rintro ⟨t,off⟩
  have r : R ∈ Feasible p c := ⟨t.posSemidef,a,fun i j l => (b i j l).ge⟩
  have z := certify hp sp r t off (fun i j l => by rw [b i j l,sub_self,mul_zero])
  exact ((exactPairs hp sp sym lt r z h).mpr (fun i j l _ => b i j l)).trans
    (le_antisymm (best _ r) (z _ g))

end SignalRead.Extension
