import ModularTime.WindingPhase

noncomputable section
namespace ModularTime.Windings
open Real

/-- The normalized squared failure of the triangle relation. -/
def loss (t u v : ℝ) := 2 - 2*C t*C v - 2*S t*C (v-u) + 2*C t*S t*C u
def tol (t h : ℝ) := C t*S t*h/4

theorem expanded (t u v : ℝ) :
    loss t u v = (C t+S t*C u-C v)^2 + (S t*S u-S v)^2 := by
  rw [loss,csub]
  linear_combination -circle t - circle v - S t^2 * circle u

theorem nonneg (t u v : ℝ) : 0 ≤ loss t u v := by rw [expanded]; positivity

theorem flip (t u v : ℝ) : loss t (-u) (-v) = loss t u v := by
  simp only [loss,cneg,show -v - -u = -(v-u) by ring]

private lemma small_cos {t u v h : ℝ} (p : 0 < C t*S t)
    (a : |C t+S t*C u-C v| ≤ tol t h) (b : |S t*S u-S v| ≤ tol t h) :
    |C u| ≤ 5*h/8 := by
  have g : |S t*C u| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (bs _) (abs_nonneg _) (bc _)
  have j : |S t*S u| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (bs _) (abs_nonneg _) (bs _)
  have r : |C t+S t*C u+C v| ≤ 3 := by
    exact (abs_add_le _ _).trans (by linarith [abs_add_le (C t) (S t*C u), bc t,bc v])
  have w : |S t*S u+S v| ≤ 2 := (abs_add_le _ _).trans (by linarith [bs v])
  have id : (C t+S t*C u-C v)*(C t+S t*C u+C v) + (S t*S u-S v)*(S t*S u+S v) =
      2*(C t*S t)*C u := by
    linear_combination circle t - circle v + S t^2 * circle u
  have z : |2*(C t*S t)*C u| ≤ tol t h*3 + tol t h*2 := by
    rw [← id]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul a r (abs_nonneg _) ((abs_nonneg _).trans a))
      (mul_le_mul b w (abs_nonneg _) ((abs_nonneg _).trans b))
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*(C t*S t))] at z
  apply le_of_mul_le_mul_left _ p
  unfold tol at z
  linarith

theorem locate {t u v h : ℝ} (p : 0 < C t*S t) (ph : 0 ≤ h)
    (H : loss t u v ≤ tol t h ^2) (su : 0 ≤ S u) :
    |C u| ≤ h ∧ ∃ i j : ℤ, |u-(i+1/4)| ≤ h ∧ |v-(j+t)| ≤ h := by
  rw [expanded] at H
  have pt : 0 ≤ tol t h := by unfold tol; positivity
  have ht : tol t h ≤ h/4 := by
    have : C t*S t ≤ 1 := by
      rw [← abs_of_pos p, abs_mul]; exact mul_le_one₀ (bc _) (abs_nonneg _) (bs _)
    unfold tol
    linarith [mul_le_mul_of_nonneg_right this ph]
  have a : |C t+S t*C u-C v| ≤ tol t h := by
    apply le_of_sq_le_sq _ pt; rw [sq_abs]; linarith [sq_nonneg (S t*S u-S v)]
  have b : |S t*S u-S v| ≤ tol t h := by
    apply le_of_sq_le_sq _ pt; rw [sq_abs]; linarith [sq_nonneg (C t+S t*C u-C v)]
  have q := small_cos p a b
  have w : |S u-1| ≤ 5*h/8 := by
    refine le_trans (b := |C u|) ?_ q
    rw [abs_of_nonpos (by linarith [(abs_le.mp (bs u)).2] : S u-1 ≤ 0)]
    nlinarith [sq_abs (C u),abs_nonneg (C u),circle u,
      mul_nonneg su (sub_nonneg.mpr (abs_le.mp (bs u)).2)]
  have g : |C v-C t| ≤ h := by
    rw [show C v-C t = S t*C u-(C t+S t*C u-C v) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_left (abs_nonneg (C u)) (bs t)]
  have j : |S v-S t| ≤ h := by
    rw [show S v-S t = S t*(S u-1)-(S t*S u-S v) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_of_le_one_left (abs_nonneg (S u-1)) (bs t)]
  obtain ⟨i,hi⟩ := lift (x := u) (y := 1/4) (h := h) (by rw [c4,sub_zero]; linarith)
    (by rw [s4]; linarith)
  obtain ⟨l,hl⟩ := lift g j
  exact ⟨by linarith,i,l,hi,hl⟩

end ModularTime.Windings

