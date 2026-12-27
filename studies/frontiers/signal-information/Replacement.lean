import Frontiers.signal_information.extensions.Fidelity

/-! Replace a finite mixed source by real unit vectors, for one fixed
prior, while improving all its pairwise root fidelities weakly.
This is an existence theorem, with no requirement of a common channel. -/
namespace SignalRead
open SignalInfo SignalLab Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {n : ℕ} {p : Fin n → ℝ} {c : Fin n → Fin n → ℝ}

theorem real_signals (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    {G : RMat (Fin n)} (h : G ∈ Feasible p c) :
    ∃ (x : Vectors n n) (u : Units x), (∀ i a, (x i a).im = 0) ∧
      gram p x = toComplex G ∧ obeys (pureSignals u) c ∧
      (pureSignals u).chi hp = seriesEntropy G := by
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.1.nonneg
  have t : (toComplex A)ᴴ * toComplex A = toComplex G := by
    rw [hA]
    ext i j
    simp [toComplex, Matrix.mul_apply]
  let x : Vectors n n := fun i a => ((A a i / Real.sqrt (p i) : ℝ) : ℂ)
  have e : weighted p x = toComplex A := by
    ext a i
    simp only [weighted,Matrix.of_apply,x,toComplex,Matrix.map_apply,← Complex.ofReal_mul,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hp i)).ne']
  have g : gram p x = toComplex G := by rw [gram,e,t]
  have u : Units x := by
    intro i
    have d : gram p x i i = p i := by rw [g,toComplex,Matrix.map_apply,h.2.1]
    rw [entries hp,overlap_self,Real.sqrt_mul_self (hp i).le,← Complex.ofReal_mul] at d
    exact mul_left_cancel₀ (hp i).ne' ((Complex.ofReal_inj.mp d).trans (mul_one _).symm)
  refine ⟨x,u,fun _ _ => rfl,g,?_,?_⟩
  · intro i j ne
    rw [pure_root,closeness]
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr (mul_pos (hp i) (hp j)))
    rw [← gram_norm hp,g,toComplex,Matrix.map_apply,Complex.norm_real,Real.norm_eq_abs]
    exact (h.2.2 i j ne).trans (le_abs_self _)
  · rw [pure_chi,gram_info,seriesEntropy_eq_vNEntropy h.1 (tr_one sp h)]
    exact congr_entropy g _ _

variable [NeZero n] {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

theorem replace_noise (R : Ensemble n E) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) :
    ∃ (x : Vectors n n) (u : Units x), (∀ i a, (x i a).im = 0) ∧
      (∀ i j, root (R.state i) (R.state j) ≤
        root ((pureSignals u).state i) ((pureSignals u).state j)) ∧
      R.chi hp ≤ (pureSignals u).chi hp := by
  obtain ⟨G,h,_,_,cap⟩ := closed_bound hp sp (c := fun i j => root (R.state i) (R.state j))
    (fun _ _ => root_symm _ _) (fun i j _ => root_le (R.ps i) (R.ps j) (R.tr i) (R.tr j))
  obtain ⟨x,u,r,_,o,v⟩ := real_signals hp sp h
  refine ⟨x,u,r,?_,(cap E R (fun _ _ _ => le_rfl)).trans_eq v.symm⟩
  intro i j
  by_cases ne : i ≠ j
  · exact o i j ne
  have := not_ne_iff.mp ne
  subst j
  rw [pure_root,closeness,overlap_self,u i,Complex.ofReal_one,norm_one]
  exact root_le (R.ps i) (R.ps i) (R.tr i) (R.tr i)

end
end SignalRead
