import ClockFlow.LogControl

/-! Scalar error of replacing a real translation with a continuous
function of the heat kernel on the closed spectral interval. -/
noncomputable section
namespace ClockFlow.Cutoff
open Real
variable {r t s p L : ℝ}

def cis (x : ℝ) := Complex.exp (x*Complex.I)
def tail (L p : ℝ) := 1/(1+exp (2*L)*exp (-p))

theorem unit (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem phase_speed (x : ℝ) : HasDerivAt cis (cis x*Complex.I) x := by
  simpa [cis] using ((hasDerivAt_id' x).ofReal_comp.mul_const Complex.I).cexp

theorem length (x y : ℝ) : ‖cis x - cis y‖ ≤ |x-y| := by
  have g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (phase_speed t).hasDerivWithinAt)
    (fun t _ => (by rw [norm_mul,unit,Complex.norm_I,one_mul] : ‖cis t*Complex.I‖ ≤ 1))
    (convex_univ (𝕜 := ℝ)) (Set.mem_univ y) (Set.mem_univ x)
  simpa using g

theorem clip (p s a : ℝ) (h : 0 < a) :
    ‖cis (s*p) - cis (-s*log (exp (-p)+a))‖ ≤
    (2+|s|) * (1/(1+1/a*exp (-p))) := by
  let w := ‖cis (s*p) - cis (-s*log (exp (-p)+a))‖
  have low : w ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [unit,unit]; norm_num
  have z := exp_pos (-p)
  have high : w ≤ |s| * (a/exp (-p)) := by
    apply (length _ _).trans
    rw [show s*p - -s*log (exp (-p)+a) = s*log (1+a/exp (-p)) by
      rw [show 1+a/exp (-p)=(exp (-p)+a)/exp (-p) by field_simp,
        log_div (by positivity) z.ne', log_exp]
      ring,abs_mul,abs_of_nonneg (log_nonneg (by linarith [div_pos h z] : 1 ≤ 1+a/exp (-p)))]
    exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (show 0 < 1+a/exp (-p) by positivity)]) (abs_nonneg _)
  rw [← mul_div_assoc, mul_one,le_div_iff₀ (by positivity)]
  have k : w*(1/a*exp (-p)) ≤ |s| := by
    apply (mul_le_mul_of_nonneg_right high (by positivity : 0 ≤ 1/a*exp (-p))).trans
    apply le_of_eq
    field_simp
  change w * _ ≤ _
  linarith

theorem regularize (p s L : ℝ) :
    ‖cis (s*p)-cis (-s*log (exp (-p)+exp (-(2*L))))‖ ≤ (2+|s|) * tail L p := by
  have g := clip p s (exp (-(2*L))) (exp_pos _)
  rwa [show 1/exp (-(2*L))=exp (2*L) by rw [exp_neg,div_inv_eq_mul,one_mul]] at g

theorem tail_error (h : 0 < L) (g : 0 ≤ p) :
    tail L p^2 ≤ exp (-2*L) + p/L := by
  rw [tail,one_div]
  rcases le_total p L with a|a
  · apply le_add_of_le_of_nonneg _ (div_nonneg g h.le)
    rw [← exp_add,inv_pow,neg_mul,exp_neg]
    apply inv_anti₀ (exp_pos _)
    have k := exp_le_exp.mpr (show L ≤ 2*L + -p by linarith)
    rw [show exp (2*L) = exp L * exp L by rw [two_mul,exp_add]]
    rw [sq]
    apply mul_self_le_mul_self (exp_pos _).le
    linarith
  · rw [← exp_add]
    have b := (one_le_div h).mpr a
    apply le_add_of_nonneg_of_le (exp_pos _).le
    apply le_trans _ b
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [exp_pos (2*L + -p)]))

end ClockFlow.Cutoff
