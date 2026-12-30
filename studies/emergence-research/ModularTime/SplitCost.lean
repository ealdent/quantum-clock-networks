import ModularTime.SplitMean

/-! A single bound on gap costs applies to moments of every order. -/
namespace ModularTime.Split
open Real Finset
noncomputable section
variable {I : Type*} [Fintype I] {p E : I → ℝ} {k h B : ℝ}

theorem inflation (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (l : ∀ i, 0 ≤ E i) (u : ∀ i, E i ≤ B)
    (r : 0 ≤ h) (a : k*h ≤ 1/2) (x : 0 ≤ k) (b : h*B ≤ 1/2)
    {g : ℝ → ℝ} {C : ℝ} (m : 0 ≤ C) (n : ∀ t, 0 ≤ g t)
    (z : ∀ t, |t| ≤ B+k → g t ≤ C) :
    cost (probs p E k h) (lifted E k) g ≤ cost p E g + 4*h*B*C := by
  let v := fun i => fraction k h (E i)
  have y (i j : I) (w t : ℝ) (o : |w| ≤ B+k) :
      (1-v i)*v j*(g w-g t) ≤ 2*h*B*C := by
    obtain ⟨d,e,_⟩ := valid r a b (l i) (u i)
    obtain ⟨f,_,q⟩ := valid r a b (l j) (u j)
    apply (mul_le_mul_of_nonneg_left ((sub_le_self _ (n t)).trans (z _ o))
      (mul_nonneg (sub_nonneg.mpr e) f)).trans
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left f (sub_le_self _ d)).trans q) m
  rw [off_diagonal,cost]
  have add (t : I → ℝ) :
      ∑ i, p i * t i + 4*h*B*C = ∑ i, p i*(t i+4*h*B*C) := by
    simp only [mul_add,sum_add_distrib,← sum_mul,p1,one_mul]
  rw [add]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (p0 i)
  rw [add]
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (p0 j)
  rw [mul_comm (fraction k h (E i)) (1-fraction k h (E j))]
  have w := y i j (E i-(E j+k)) (E i-E j)
    (abs_le.mpr (by constructor <;> linarith [l i,l j,u i,u j]))
  have t := y j i (E i+k-E j) (E i-E j)
    (abs_le.mpr (by constructor <;> linarith [l i,l j,u i,u j]))
  unfold v at w t
  linarith

theorem experiment (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (l : ∀ i, 0 ≤ E i) (u : ∀ i, E i ≤ B)
    (r : 0 ≤ h) (a : k*h ≤ 1/2) (x : 0 ≤ k) (b : h*B ≤ 1/2)
    {J : Type*} (T D : J → ℝ) (A : J → ℤ) (v : ∀ i, k*T i=A i+D i)
    {R : ℝ} (o : ∀ i, |D i| ≤ R) :
    ∃ (q F : I ⊕ I → ℝ), (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
      (∀ i, E i = 0 → q (.inr i) = 0) ∧
      (∀ g : ℝ → ℝ, ∀ C : ℝ, 0 ≤ C → (∀ t, 0 ≤ g t) → (∀ t, |t| ≤ B+k → g t ≤ C) →
        cost q F g ≤ cost p E g + 4*h*B*C) ∧
      ∀ i j, |‖amplitude q F ((T i-h*D i)-(T j-h*D j))‖^2 -
        ‖amplitude p E (T i-T j)‖^2| ≤ 16*π^2*B*h*R^2 := by
  refine ⟨probs p E k h,lifted E k,positive p0 l u r a b,normal p1 E k h,?_,
    fun _ _ m n z => inflation p0 p1 l u r a x b m n z,?_⟩
  · intro i e
    simp [probs,fraction,e]
  intro i j
  rw [same_signal]
  exact ambiguity p0 p1 l u r a x b _ _ (v i) (v j) (o i) (o j)

end
end ModularTime.Split
