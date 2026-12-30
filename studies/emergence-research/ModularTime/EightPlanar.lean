import ModularTime.EightSupport

noncomputable section
namespace ModularTime.Undated
open Real

private lemma productRoot {a b : ℝ} :
    √(2 + 2*cos a) * √(2 + 2*cos b) =
      2*|cos ((a-b)/2) + cos ((a+b)/2)| := by
  have root (x : ℝ) : √(2+2*cos x) = 2*|cos (x/2)| := by
    have h := Real.cos_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at h
    rw [show 2 + 2*cos x = (2*cos (x/2))^2 by linarith, Real.sqrt_sq_eq_abs,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [root, root, Real.cos_add_cos, show ((a-b)/2+(a+b)/2)/2 = a/2 by ring,
    show ((a-b)/2-(a+b)/2)/2 = -(b/2) by ring, Real.cos_neg, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

def cap (u r s : ℝ) : ℝ := √(3+2*u-2*r-2*s) + (√(2+2*r) + √(2+2*s)) - k*u

theorem capPlanar (a b : ℝ) :
    cap (cos (a-b)) (cos a) (cos b) ≤ 7*k := by
  let m := cos ((a-b)/2)
  let n := cos ((a+b)/2)
  let P := √(3+2*cos (a-b)-2*cos a-2*cos b)
  let Q := √(2+2*cos a) + √(2+2*cos b)
  have hm : -1 ≤ m := Real.neg_one_le_cos _
  have hn : -1 ≤ n := Real.neg_one_le_cos _
  have hm' : m ≤ 1 := Real.cos_le_one _
  have hn' : n ≤ 1 := Real.cos_le_one _
  have hu : cos (a-b) = 2*m^2-1 := by
    exact (show a-b = 2*((a-b)/2) by ring).symm ▸ Real.cos_two_mul ((a-b)/2)
  have hrs : cos a + cos b = 2*n*m := Real.cos_add_cos _ _
  have hnn : 0 ≤ 3+2*cos (a-b)-2*cos a-2*cos b := by
    nlinarith [sq_nonneg (2*m-n),mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn')]
  have p : P^2 = 4*m^2+1-4*m*n := by unfold P; rw [Real.sq_sqrt hnn]; linarith
  have q : Q^2 = 4*(1+m*n+|m+n|) := by
    unfold Q
    rw [add_sq, Real.sq_sqrt (by linarith [Real.neg_one_le_cos a]),
        Real.sq_sqrt (by linarith [Real.neg_one_le_cos b]), mul_assoc, productRoot]
    change _ + 2*(2*|m+n|) + _ = _
    linarith
  change P + Q - k*cos (a-b) ≤ _
  rw [hu]
  rcases le_total 0 (m+n) with h|h
  · rw [abs_of_nonneg h] at q
    exact twoVariables hm hn' p (by linarith)
  · rw [abs_of_nonpos h] at q
    rw [← neg_sq m]
    exact twoVariables (by linarith : -1 ≤ -m) (by linarith : -n ≤ 1)
      (by linarith : P^2 = _) (by linarith)

end ModularTime.Undated

