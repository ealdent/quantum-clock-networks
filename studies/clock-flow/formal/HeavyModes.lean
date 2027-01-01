import ClockFlow.RealSteps

/-! Two internal directions of a chiral current. One basis is the
45-degree rotation of the other. Ignore common scalar phases. -/
noncomputable section
namespace ClockFlow.Heavy
open Real Cutoff
variable {z w : ℂ} {p : ℝ}

abbrev Fiber := ℂ × ℂ

def sqNorm (x : Fiber) := ‖x.1‖^2+‖x.2‖^2
def diag (z : ℂ) (x : Fiber) : Fiber := (z*x.1,x.2)
def mix (w : ℂ) (x : Fiber) : Fiber :=
  (((w+1)*x.1+(w-1)*x.2)/2, ((w-1)*x.1+(w+1)*x.2)/2)

theorem rotate (z w : ℂ) (x : Fiber) :
    diag z (mix w x)-mix w (diag z x) =
      ((z-1)*(w-1)/2) • (x.2,-x.1) := by
  ext <;> simp [diag,mix] <;> ring

theorem contrast (z w : ℂ) (x : Fiber) :
    sqNorm (diag z (mix w x)-mix w (diag z x)) =
      (‖z-1‖^2*‖w-1‖^2/4)*sqNorm x := by
  rw [rotate]
  simp [sqNorm,norm_neg]
  ring

theorem chord (p : ℝ) : ‖cis p-1‖^2 = 2-2*cos p := by
  rw [cis,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,Complex.one_re,neg_zero,add_zero,Complex.sub_im,Complex.add_im,
    Complex.mul_I_im,Complex.one_im,zero_add,sub_zero]
  nlinarith [sin_sq_add_cos_sq p]

theorem negative (h : 1/2 ≤ p) (k : p ≤ 3/2) : cos (π*p) ≤ 0 :=
  cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

theorem visible (h : 2/3 ≤ p) (k : p ≤ 3/2) (x : Fiber) :
    sqNorm x ≤ sqNorm (diag (cis (π*p)) (mix (cis (-(π/p))) x) -
      mix (cis (-(π/p))) (diag (cis (π*p)) x)) := by
  have u : 0 < p := by linarith
  have a := negative (by linarith : 1/2 ≤ p) k
  have b := negative (p := 1/p) (by rw [le_div_iff₀ u]; linarith)
    (by rw [div_le_iff₀ u]; linarith)
  rw [contrast,chord,chord,cos_neg,← mul_one_div π p]
  have g : 0 ≤ sqNorm x := by unfold sqNorm; positivity
  apply le_mul_of_one_le_left g
  nlinarith [mul_nonneg_of_nonpos_of_nonpos a b]

theorem split_sq (x : Fiber) :
    2*sqNorm x = ‖x.1+x.2‖^2+‖x.1-x.2‖^2 := by
  rw [sqNorm,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem mix_bound (g : ‖w‖ ≤ 1) (x : Fiber) : sqNorm (mix w x) ≤ sqNorm x := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  have t : (mix w x).1+(mix w x).2=w*(x.1+x.2) := by simp [mix]; ring
  have u : (mix w x).1-(mix w x).2=x.1-x.2 := by simp [mix]; ring
  rw [split_sq,split_sq,t,u,norm_mul]
  apply add_le_add _ le_rfl
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) g) 2

theorem diag_bound (g : ‖z‖ ≤ 1) (x : Fiber) : sqNorm (diag z x) ≤ sqNorm x := by
  simp only [sqNorm,diag,norm_mul]
  apply add_le_add _ le_rfl
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) g) 2

end ClockFlow.Heavy
