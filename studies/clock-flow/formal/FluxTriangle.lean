import ClockFlow.FluxEquivalence

/-! In dimension three one scalar determines all circulations.
The row inequalities can be eliminated exactly. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Finset
variable {p : Three → ℝ} {A : Edge Three}

def Capacity (p : Three → ℝ) (t : ℝ) :=
  |t| ≤ p 0+p 1+p 2 ∧ |t| ≤ 2*(p 0+p 1) ∧
  |t| ≤ 2*(p 1+p 2) ∧ |t| ≤ 2*(p 2+p 0)

theorem capacity (s : Skew A) (h : Feasible p A) :
    Capacity p (curl A 0 1 2) := by
  obtain ⟨g,b⟩ := h
  let B := residual A g
  have sk := residual_skew s g
  have u := b 0
  have v := b 1
  have w := b 2
  simp only [Fin.sum_univ_three,skew_diag sk,abs_zero,sk 0 1,sk 1 2,sk 2 0,
    abs_neg] at u v w
  have t : curl A 0 1 2 = B 0 1+B 1 2+B 2 0 := by unfold curl B residual; ring
  have r : |curl A 0 1 2| ≤ |B 0 1|+|B 1 2|+|B 2 0| := by
    rw [t]
    exact (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
  unfold B at r
  unfold Capacity
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [r,u,v,w,abs_nonneg (residual A g 0 1),
    abs_nonneg (residual A g 1 2),abs_nonneg (residual A g 2 0)]

theorem allocate {t : ℝ} (h : Capacity p t) (b : ∀ i, 0 ≤ p i) :
    ∃ x y : ℝ, |x|+|t-x-y| ≤ 2*p 0 ∧ |x|+|y| ≤ 2*p 1 ∧ |y|+|t-x-y| ≤ 2*p 2 := by
  obtain ⟨r,j,k,l⟩ := h
  let x := max 0 (|t|-2*p 2)
  let y := max 0 (|t|-2*p 0)
  let z := max 0 (|t|-2*p 1)
  have m : x+y+z ≤ |t| := by
    unfold x y z
    simp only [max_def]
    split_ifs <;> linarith [abs_nonneg t,b 0,b 1,b 2]
  have q : 0 ≤ x := le_max_left _ _
  have u : 0 ≤ y := le_max_left _ _
  have v : 0 ≤ z := le_max_left _ _
  have a : |t|-2*p 2 ≤ x := le_max_right _ _
  have c : |t|-2*p 0 ≤ y := le_max_right _ _
  have d : |t|-2*p 1 ≤ z := le_max_right _ _
  rcases le_total 0 t with e|e
  · refine ⟨x,y,?_⟩
    rw [abs_of_nonneg e] at m a c d
    rw [abs_of_nonneg q,abs_of_nonneg u,abs_of_nonneg (show 0 ≤ t-x-y by linarith)]
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨-x,-y,?_⟩
  rw [abs_of_nonpos e] at m a c d
  rw [abs_neg,abs_neg,abs_of_nonneg q,abs_of_nonneg u,
    abs_of_nonpos (show t- -x- -y ≤ 0 by linarith)]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem three_test (s : Skew A) (b : ∀ i, 0 ≤ p i) :
    Feasible p A ↔ Capacity p (curl A 0 1 2) := by
  refine ⟨capacity s,fun h => ?_⟩
  obtain ⟨x,y,u,v,w⟩ := allocate h b
  let g : Three → ℝ := ![0,A 0 1-x,A 0 1-x+A 1 2-y]
  have a : residual A g 0 1 = x := by simp [residual,g]
  have c : residual A g 1 2 = y := by simp [residual,g]; ring
  have d : residual A g 2 0 = curl A 0 1 2-x-y := by simp [residual,g,curl]; ring
  have sk := residual_skew s g
  refine ⟨g,fun i => ?_⟩
  have three : ∀ i : Three, i=0 ∨ i=1 ∨ i=2 := by decide
  rcases three i with rfl|rfl|rfl <;> simp only [Fin.sum_univ_three,skew_diag sk,sk 0 1,sk 1 2,sk 2 0,
    a,c,d,abs_neg,abs_zero,zero_add,add_zero] <;> linarith only [u,v,w]

end ClockFlow.Flux.Record
