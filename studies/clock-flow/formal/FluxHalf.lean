import ClockFlow.FluxDecompose

/-! Every realizable skew at half strength is realizable by an
explicit separable joint state with the same marginals. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexOrder
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Edge I} {p : I → ℝ}

theorem sep_state (h : Skew A) (b : Budget p A) : Separable (state p A) := by
  have f : Separable (state (used A) A) := by
    rw [patches h]
    apply Separable.sum
    rintro ⟨i,j⟩
    apply tile_sep
    intro e
    change i = j at e
    subst j
    simp [skew_diag h]
  convert f.add (same_product p b) using 1
  ext x y : 1
  by_cases l : x=y
  · subst y
    rw [add_apply,state_diag p h,state_diag (used A) h,diagonal_apply_eq]
    by_cases q : x.1=x.2
    · simp [mass,reserve,q]
      ring
    simp [mass,q]
  simp [state,phaseBlock,l]

theorem separable_realization [Nonempty I] (s : Skew A)
    (g : I → ℝ) (b : Budget p (residual A g)) :
    ∃ W, Coupling p W ∧ Separable W ∧ Conserves W ∧ Fits W A := by
  have sk := residual_skew s g
  have b' : Budget (fun i => 2*p i) (residual A g) :=
    fun i => (b i).trans (by linarith [b.nonneg i])
  have u := coupled sk b'
  refine ⟨_,u,sep_state sk b,conserve _ _,?_⟩
  intro B C k
  rw [read_exchange u.pos.isHermitian (difference p sk) k.1.herm k.2.1.herm,
    recover p sk,same_flux g A k]

theorem half [Nonempty I] (s : Skew A) (f : Feasible p A) :
    ∃ W, Coupling p W ∧ Separable W ∧ Conserves W ∧ Fits W (scale (1/2) A) := by
  obtain ⟨g,b⟩ := f
  apply separable_realization (scaled_skew s _) (fun i => g i/2)
  have t (i j : I) : residual (scale (1/2) A) (fun k => g k/2) i j =
      residual A g i j / 2 := by simp only [residual,scale]; ring
  intro i
  simp only [t,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),← sum_div]
  have r : ∑ j, |residual A g i j| ≤ 2*p i := b i
  linarith

end ClockFlow.Flux.Record
