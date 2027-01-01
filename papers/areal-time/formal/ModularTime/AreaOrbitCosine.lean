import ModularTime.AreaSharpScore
import ModularTime.AreaFreeEnds

/-! The oscillating excitation terms are orthogonal in the hidden time.
There is no independence assumption on the vectors multiplying them. -/
noncomputable section
namespace ModularTime.Gowdy.Typical
open Real Finset MeasureTheory
set_option maxHeartbeats 950000

def wave (j : ℕ) (θ t : ℝ) := cos (2 * j * t + θ)

theorem wave_cont (j : ℕ) (θ : ℝ) : Continuous (wave j θ) := by
  unfold wave
  fun_prop

theorem cancel {n : ℤ} (hn : n ≠ 0) (θ : ℝ) :
    (∫ t in (0:ℝ)..π, cos (2*n*t+θ)) = 0 := by
  let F := fun t : ℝ => sin (2*n*t+θ)/(2*n)
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hf (t : ℝ) : HasDerivAt F (cos (2*n*t+θ)) t := by
    have hd : HasDerivAt (fun r : ℝ => 2*n*r + θ) (2*n) t := by
      simpa using (((hasDerivAt_id' t).const_mul (2*n : ℝ)).add_const θ)
    simpa only [mul_div_cancel_right₀ _ (show (2:ℝ)*n ≠ 0 by positivity)] using
      hd.sin.div_const (2*n)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t)
    ((by fun_prop : Continuous (fun t : ℝ => cos (2*n*t+θ))).intervalIntegrable _ _)]
  unfold F
  rw [show 2*n*π+θ = θ + n*(2*π) by ring, sin_add_int_mul_two_pi]
  simp

theorem wave_pair {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (θ η : ℝ) :
    (∫ t in (0:ℝ)..π, wave j θ t * wave k η t) =
      if j = k then π/2*cos (θ-η) else 0 := by
  let m := (j:ℤ) - (k:ℤ)
  let n := (j:ℤ) + (k:ℤ)
  have hn : n ≠ 0 := by unfold n; omega
  let f := fun t : ℝ => cos (2*m*t+(θ-η))
  let g := fun t : ℝ => cos (2*n*t+(θ+η))
  have he (t : ℝ) : 2*(wave j θ t * wave k η t) = f t + g t := by
    unfold wave f g m n
    rw [← mul_assoc,two_mul_cos_mul_cos]
    push_cast
    congr 2 <;> ring
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((by unfold f; fun_prop : Continuous f).intervalIntegrable _ _)
    ((by unfold g; fun_prop : Continuous g).intervalIntegrable _ _)]
  unfold g
  rw [cancel hn,add_zero]
  split_ifs with h
  · have hm : m = 0 := by unfold m; omega
    unfold f
    simp only [hm, Int.cast_zero, mul_zero, zero_mul, zero_add, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    ring
  · exact (cancel (show m ≠ 0 by unfold m; omega) _).trans (mul_zero _).symm

end ModularTime.Gowdy.Typical
