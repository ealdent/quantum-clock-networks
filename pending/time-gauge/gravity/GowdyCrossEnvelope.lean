import GowdyCrossLines

/-! # Two-sided integral estimate for characteristic iteration -/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set Real
variable {u v w : Bundle} {l r s B D K : ℝ}
open MeasureTheory
open scoped Interval
variable {f : Profile} {t : ℝ}

/-- An even time weight allows contraction on both sides of the data slice. -/
def envelope (K s t : ℝ) := exp (2*K*(t-s)) + exp (2*K*(s-t))

theorem envelope_cont (K s : ℝ) : Continuous (envelope K s) := by
  unfold envelope
  fun_prop

theorem envelope_one (K s t : ℝ) : 1 ≤ envelope K s t := by
  unfold envelope
  rcases le_total 0 (2*K*(t-s)) with h|h
  · exact (one_le_exp_iff.mpr h).trans (le_add_of_nonneg_right (exp_pos _).le)
  · exact (one_le_exp_iff.mpr (show 0 ≤ 2*K*(s-t) by linarith)).trans
      (le_add_of_nonneg_left (exp_pos _).le)

def kernel (K s D t : ℝ) := K * (D * envelope K s t)

theorem kernel_cont (K s D : ℝ) : Continuous (kernel K s D) :=
  continuous_const.mul (continuous_const.mul (envelope_cont K s))

theorem kernel_int (K s D t : ℝ) :
    ∫ b in s..t, kernel K s D b = D/2 * (exp (2*K*(t-s)) - exp (2*K*(s-t))) := by
  let G := fun b : ℝ => D/2 * (exp (2*K*(b-s)) - exp (2*K*(s-b)))
  have hg (b : ℝ) : HasDerivAt G (kernel K s D b) b := by
    have h := (((((hasDerivAt_id' b).sub_const s).const_mul (2*K)).exp).sub
      ((((hasDerivAt_id' b).const_sub s).const_mul (2*K)).exp)).const_mul (D/2)
    convert h using 1
    unfold kernel envelope
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hg b)
    ((kernel_cont K s D).intervalIntegrable s t)]
  simp [G]

theorem envelope_int {g : ℝ → ℝ} (hd : 0 ≤ D)
    (hg : ∀ b ∈ uIcc s t, |g b| ≤ kernel K s D b) :
    |∫ b in s..t, g b| ≤ D/2 * envelope K s t := by
  have h : |∫ b in s..t, g b| ≤ |∫ b in s..t, kernel K s D b| := by
    rw [← Real.norm_eq_abs]
    rcases le_total s t with h|h
    · refine (intervalIntegral.norm_integral_le_of_norm_le h ?_
        ((kernel_cont K s D).intervalIntegrable s t)).trans (le_abs_self _)
      exact Eventually.of_forall fun b hb => by
        rw [Real.norm_eq_abs]
        exact hg b (uIoc_subset_uIcc (by rwa [uIoc_of_le h]))
    · rw [intervalIntegral.integral_symm, norm_neg, intervalIntegral.integral_symm
        (f := kernel K s D),abs_neg]
      refine (intervalIntegral.norm_integral_le_of_norm_le h ?_
        ((kernel_cont K s D).intervalIntegrable t s)).trans (le_abs_self _)
      exact Eventually.of_forall fun b hb => by
        rw [Real.norm_eq_abs]
        exact hg b (uIoc_subset_uIcc (by rwa [uIoc_of_ge h]))
  refine h.trans ?_
  rw [kernel_int,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D/2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (abs_sub _ _).trans (by simp [envelope,abs_of_pos (exp_pos _)])

#print axioms envelope_cont
#print axioms envelope_one
#print axioms kernel_cont
#print axioms kernel_int
#print axioms envelope_int

end ADM.Gowdy.Cross.Char
