import ModularTime.Faint

/-! Pure realizations and any nonnegative cost of an energy gap. -/
namespace ModularTime.Split
open Real Finset Returns Unwrap
noncomputable section
variable {I : Type*} [Fintype I] {p E : I → ℝ} {k h B : ℝ}

def probs (p E : I → ℝ) (k h : ℝ) : I ⊕ I → ℝ :=
  Sum.elim (fun i => p i*(1-fraction k h (E i))) (fun i => p i*fraction k h (E i))
def lifted (E : I → ℝ) (k : ℝ) : I ⊕ I → ℝ := Sum.elim E (fun i => E i + k)

def cost (p E : I → ℝ) (g : ℝ → ℝ) :=
  ∑ i, p i * ∑ j, p j * g (E i-E j)

theorem same_signal (p E : I → ℝ) (k h s : ℝ) :
    amplitude (probs p E k h) (lifted E k) s = divided p E k h s := by
  simp only [amplitude,divided,avg,Fintype.sum_sum_type,probs,lifted,
    Sum.elim_inl,Sum.elim_inr,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold level
  push_cast
  ring

theorem normal (p1 : ∑ i, p i = 1) (E : I → ℝ) (k h : ℝ) :
    ∑ i, probs p E k h i = 1 := by
  rw [Fintype.sum_sum_type,← sum_add_distrib,← p1]
  apply sum_congr rfl
  intro i _
  simp only [probs,Sum.elim_inl,Sum.elim_inr];ring

omit [Fintype I] in
theorem positive (p0 : ∀ i, 0 ≤ p i) (l : ∀ i, 0 ≤ E i) (u : ∀ i, E i ≤ B)
    (r : 0 ≤ h) (a : k*h ≤ 1/2) (b : h*B ≤ 1/2) :
    ∀ i, 0 ≤ probs p E k h i := by
  rintro (i|i)
  · exact mul_nonneg (p0 i) (sub_nonneg.mpr (valid r a b (l i) (u i)).2.1)
  exact mul_nonneg (p0 i) (valid r a b (l i) (u i)).1

theorem shifted_mean (p E : I → ℝ) (k h : ℝ) (g : ℝ → ℝ) :
    ∑ i, probs p E k h i * g (lifted E k i) =
    ∑ i, p i * ((1-fraction k h (E i))*g (E i)+fraction k h (E i)*g (E i+k)) := by
  rw [Fintype.sum_sum_type,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [probs,lifted,Sum.elim_inl,Sum.elim_inr];ring

theorem off_diagonal (p E : I → ℝ) (k h : ℝ) (g : ℝ → ℝ) :
    cost (probs p E k h) (lifted E k) g =
    ∑ i, p i * ∑ j, p j *
      (g (E i-E j)
        + (1-fraction k h (E i))*fraction k h (E j)*(g (E i-(E j+k))-g (E i-E j))
        + fraction k h (E i)*(1-fraction k h (E j))*(g (E i+k-E j)-g (E i-E j))) := by
  unfold cost
  rw [shifted_mean p E k h (fun x => ∑ j, probs p E k h j * g (x-lifted E k j))]
  apply sum_congr rfl
  intro i _
  rw [shifted_mean p E k h (fun y => g (E i-y)),shifted_mean p E k h (fun y => g (E i+k-y)),
    mul_sum,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [add_sub_add_right_eq_sub]
  ring

end
end ModularTime.Split
