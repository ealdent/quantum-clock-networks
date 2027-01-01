import ModularTime.AreaOrbitSmooth

/-! In the variable θ = arctan x the dilation marginal is a tilted
power of the cosine. Its first two moments follow by ordinary calculus.
Here d = n + 4 is the effective radial dimension parameter. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Set MeasureTheory
set_option maxHeartbeats 1050000

def base (n : ℕ) (d t : ℝ) := cos t ^ (n+2) * exp (d*t)
def first (n : ℕ) (d t : ℝ) := sin t * cos t ^ (n+1) * exp (d*t)
def second (n : ℕ) (d t : ℝ) := sin t ^ 2 * cos t ^ n * exp (d*t)
def total (f : ℝ → ℝ) := ∫ t in -(π/2)..π/2, f t

theorem exp_derivative (d t : ℝ) :
    HasDerivAt (fun u => exp (d*u)) (exp (d*t)*d) t := by
  simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).exp

theorem base_derivative (n : ℕ) (d t : ℝ) :
    HasDerivAt (base n d) (d*base n d t - (n+2:ℝ)*first n d t) t := by
  unfold base first
  convert ((hasDerivAt_cos t).fun_pow (n+2)).mul (exp_derivative d t) using 1
  simp only [Nat.cast_add,Nat.cast_ofNat,show n+2-1 = n+1 by omega]
  ring

theorem first_derivative (n : ℕ) (d t : ℝ) :
    HasDerivAt (first n d) (base n d t+d*first n d t-(n+1:ℝ)*second n d t) t := by
  unfold base first second
  convert ((hasDerivAt_sin t).mul ((hasDerivAt_cos t).fun_pow (n+1))).mul
    (exp_derivative d t) using 1
  simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,Pi.mul_apply]
  ring

theorem kernel_moments (n : ℕ) (d : ℝ) :
    (n+2:ℝ)*total (first n d) = d*total (base n d) ∧
    (n+1:ℝ)*total (second n d) = total (base n d)+d*total (first n d) := by
  have h0 : Continuous (base n d) := by unfold base; fun_prop
  have h1 : Continuous (first n d) := by unfold first; fun_prop
  have h2 : Continuous (second n d) := by unfold second; fun_prop
  have he (f g : ℝ → ℝ) (h : ∀ t, HasDerivAt f (g t) t) (hc : Continuous g)
      (hl : f (-(π/2)) = 0) (hu : f (π/2) = 0) : total g = 0 := by
    unfold total
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (hc.intervalIntegrable _ _),hl,hu,sub_zero]
  have a := he _ _ (base_derivative n d)
    ((continuous_const.mul h0).sub (continuous_const.mul h1))
    (by simp [base]) (by simp [base])
  have b := he _ _ (first_derivative n d)
    ((h0.add (continuous_const.mul h1)).sub (continuous_const.mul h2))
    (by simp [first]) (by simp [first])
  unfold total at *
  rw [intervalIntegral.integral_sub ((h0.intervalIntegrable _ _).const_mul _)
    ((h1.intervalIntegrable _ _).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at a
  rw [intervalIntegral.integral_sub ((h0.intervalIntegrable _ _).add
    ((h1.intervalIntegrable _ _).const_mul _)) ((h2.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_add (h0.intervalIntegrable _ _) ((h1.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at b
  exact ⟨(sub_eq_zero.mp a).symm,(sub_eq_zero.mp b).symm⟩

end ModularTime.Gowdy.Typical
