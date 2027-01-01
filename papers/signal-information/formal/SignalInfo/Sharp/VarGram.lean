import SignalInfo.Mixed.Replacement

/-! Convert between the real Gram region and finite ensembles with the
same prior. On nonnegative entries the pure realization has the exact
normalized entries as its root fidelities, including on the diagonal. -/
noncomputable section
namespace SignalRead.Sharp
open SignalInfo SignalLab Matrix Finset

variable {n : ℕ} {p : Fin n → ℝ} {G : RMat (Fin n)}

theorem realizeNonnegative (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (g : G ∈ Feasible p 0) :
    ∃ (x : Vectors n n) (u : SignalLab.Units x), (∀ i a, (x i a).im = 0) ∧
      gram p x = toComplex G ∧ (pureSignals u).chi hp = seriesEntropy G ∧
      ∀ i j, root ((pureSignals u).state i) ((pureSignals u).state j) =
        G i j / Real.sqrt (p i * p j) := by
  obtain ⟨x,u,r,e,_,s⟩ := real_signals hp sp g
  refine ⟨x,u,r,e,s,fun i j => ?_⟩
  have pos : 0 ≤ G i j := by
    by_cases h : i = j
    · subst j
      rw [g.2.1]
      exact (hp i).le
    · simpa using g.2.2 i j h
  rw [pure_root,closeness,eq_div_iff (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j))).ne',
    mul_comm,← gram_norm hp,e,toComplex,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg pos]

theorem dominatingGram [NeZero n] (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    {E : Type} [Fintype E] [DecidableEq E] [Nonempty E] (R : Ensemble n E) :
    ∃ G ∈ Feasible p 0, R.chi hp ≤ seriesEntropy G ∧
      ∀ i j, Real.sqrt (p i * p j) * root (R.state i) (R.state j) ≤ G i j := by
  obtain ⟨G,g,_,_,cap⟩ := closed_bound hp sp (c := fun i j => root (R.state i) (R.state j))
    (fun _ _ => root_symm _ _) (fun i j _ => root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j))
  refine ⟨G,loosen (fun i j _ => root_ge _ _) g,cap E R (fun _ _ _ => le_rfl),fun i j => ?_⟩
  by_cases h : i = j
  · subst j
    rw [g.2.1,Real.sqrt_mul_self (hp i).le]
    exact mul_le_of_le_one_right (hp i).le (root_le (R.ps i) (R.ps i) (R.tr i) (R.tr i))
  · exact g.2.2 i j h

end SignalRead.Sharp
