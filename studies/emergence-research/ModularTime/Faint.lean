import ModularTime.Satellite

/-! Pairwise overlap of arbitrary pure finite superpositions. -/
namespace ModularTime.Split
open Real Finset Returns Unwrap
noncomputable section
variable {I : Type*} [Fintype I] {p E : I → ℝ} {k h B : ℝ}

def avg (p : I → ℝ) (v : I → ℂ) := ∑ i, (p i:ℂ) * v i
def amplitude (p E : I → ℝ) (t : ℝ) := avg p fun i => turn (E i*t)
def divided (p E : I → ℝ) (k h s : ℝ) :=
  avg p fun i => level (fraction k h (E i)) (E i) k s

theorem avg_le {v : I → ℂ} {a : ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (m : ∀ i, ‖v i‖ ≤ a) : ‖avg p v‖ ≤ a := by
  calc
    _ ≤ ∑ i, ‖(p i:ℂ) * v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, p i * a := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p0 i)]
      exact mul_le_mul_of_nonneg_left (m i) (p0 i)
    _ = a := by rw [← sum_mul,p1,one_mul]

theorem square {z w : ℂ} (a : ‖z‖ ≤ 1) (b : ‖w‖ ≤ 1) :
    |‖z‖^2-‖w‖^2| ≤ 2*‖z-w‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by norm_num)

theorem ambiguity (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1)
    (l : ∀ i, 0 ≤ E i) (u : ∀ i, E i ≤ B)
    (r : 0 ≤ h) (a : k*h ≤ 1/2) (x : 0 ≤ k) (b : h*B ≤ 1/2)
    {t s d e R : ℝ} (i j : ℤ) (v : k*t=i+d) (w : k*s=j+e) (o : |d| ≤ R) (f : |e| ≤ R) :
    |‖divided p E k h ((t-h*d)-(s-h*e))‖^2 - ‖amplitude p E (t-s)‖^2| ≤ 16*π^2*B*h*R^2 := by
  have bp : 0 ≤ B := by
    obtain ⟨z,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i ∈ univ, p i ≠ 0 by rw [p1];norm_num)
    exact (l z).trans (u z)
  rw [show t-h*d-(s-h*e) = t-s-h*(d-e) by ring]
  apply (square (avg_le p0 p1 (fun z =>
    inside (valid r a b (l z) (u z)).1 (valid r a b (l z) (u z)).2.1 _ _ _))
      (avg_le p0 p1 (fun _ => (modulus _).le))).trans
  rw [show 16*π^2*B*h*R^2=2*(2*π^2*B*h*(2*R)^2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold avg
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply avg_le p0 p1
  intro z
  have eq : k*(t-s)=(↑(i-j):ℝ)+(d-e) := by push_cast;linarith
  apply (split r a x b (l z) (u z) (i-j) eq).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sq_le_sq]
  exact (abs_sub _ _).trans ((add_le_add o f).trans (by rw [← two_mul];exact le_abs_self _))

end
end ModularTime.Split
