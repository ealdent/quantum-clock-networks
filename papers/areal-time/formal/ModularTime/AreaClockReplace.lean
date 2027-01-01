import ModularTime.AreaClockReliability
import ModularTime.AreaClockSpectral

/-! Compression to one real amplitude, followed by replacement of its
occupied branch with a chosen target state. The unoccupied branch is
vacuum. Link estimates also apply to weighted paths by differentiation. -/
noncomputable section
namespace ModularTime.Gowdy.Diagnostic
open Real Finset Filter Topology Set
set_option maxHeartbeats 1550000

variable {I : Type*} [Fintype I] {a Y C u v : ℝ}

theorem norm_step (x y : I → ℝ) :
    (√(∑ i, (x i)^2)-√(∑ i, (y i)^2))^2 ≤ ∑ i, (x i-y i)^2 := by
  have hx := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (x i))
  have hy := sum_nonneg (s:=univ) (fun i _ => sq_nonneg (y i))
  have h := le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ x y)
  rw [Real.sqrt_mul hx] at h
  simp_rw [show ∀ i, (x i-y i)^2 = x i^2 - 2*(x i*y i) + y i^2 from fun _ => by ring]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  linarith

def amplitude (Y : ℝ) (k p : I → ℝ) : ℝ := √(∑ i, clipped Y (k i)*p i^2)

theorem compress (x y k : I → ℝ) (hk : ∀ i, 0 ≤ k i) (hY : 0 < Y)
    (ha : a ∈ Icc (0:ℝ) 1) :
    (amplitude Y k x - amplitude Y k y)^2*(1+Y)^a ≤
        ∑ i, (x i-y i)^2*(1+k i)^a := by
  have he (f : I → ℝ) :
      ∑ i, (√(clipped Y (k i))*f i)^2 = ∑ i, clipped Y (k i)*f i^2 := by
    apply sum_congr rfl
    intro i _
    rw [mul_pow,Real.sq_sqrt (clip_mem hY (k i)).1]
  have h := norm_step (fun i => √(clipped Y (k i))*x i) (fun i => √(clipped Y (k i))*y i)
  rw [he,he] at h
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1+Y)^a))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,mul_pow,Real.sq_sqrt (clip_mem hY (k i)).1,
    clipped,max_eq_right (hk i),mul_comm _ ((x i-y i)^2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (ClockGraph.tilt ha (hk i) hY) (sq_nonneg _)

/-- An increment bound gives the corresponding bound at every point
where both paths have derivatives. -/
theorem velocity {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F} {g : ℝ → G} {x : ℝ} {v : F} {w : G}
    (hf : HasDerivAt f v x) (hg : HasDerivAt g w x)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℝ), C*‖f (x+t)-f x‖^2 ≤ ‖g (x+t)-g x‖^2) :
    C*‖v‖^2 ≤ ‖w‖^2 := by
  apply le_of_tendsto_of_tendsto
    ((hf.tendsto_slope_zero.norm.pow 2).const_mul C) (hg.tendsto_slope_zero.norm.pow 2)
  filter_upwards [h] with t ht
  rw [norm_smul,norm_smul,mul_pow,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

/-- Shrinking the original amplitude by 1/√(2 C) leaves room for
normalization and for a target of energy at most C times Y. -/
def vac (C t : ℝ) := √(1-t^2/(2*C))

theorem vac_step (hc : 1 ≤ C) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) :
    (vac C u-vac C v)^2 ≤ (u-v)^2/(2*C) := by
  have hp := zero_lt_one.trans_le hc
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (x/√C)^2 ≤ 1 := by
    rw [div_pow,Real.sq_sqrt hp.le,div_le_one hp]
    nlinarith only [hc,hx.1,hx.2]
  have h0 := ClockGraph.fill_step (fun _ : Unit => u/√C) (fun _ : Unit => v/√C)
    (by simpa using h u hu) (by simpa using h v hv)
  simp only [ClockTrace.filler,Fintype.sum_unique,← sub_div,div_pow,Real.sq_sqrt hp.le] at h0
  simpa only [vac,div_div,mul_comm C] using h0

theorem substitute (hc : 1 ≤ C) (hy : 0 < Y) (ha : a ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) {k : ℝ} (hk : 0 ≤ k)
    (he : k ≤ C*Y) :
    u^2/(2*C)*k ≤ Y*u^2 ∧
    (u-v)^2/(2*C)*(1+k)^a + (vac C u-vac C v)^2 ≤ (u-v)^2*(1+Y)^a := by
  have hp := zero_lt_one.trans_le hc
  have hh : 1 ≤ C*(1+Y)^a := one_le_mul_of_one_le_of_one_le hc
    (one_le_rpow (by linarith) ha.1)
  have h : (1+k)^a ≤ C*(1+Y)^a := by
    apply le_trans (Real.rpow_le_rpow (by positivity : 0 ≤ 1+k)
      (show 1+k ≤ C*(1+Y) by linarith only [hc,he]) ha.1)
    rw [Real.mul_rpow hp.le (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hc ha.2
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*C)]
    exact (mul_le_mul_of_nonneg_left (he.trans (show C*Y ≤ 2*C*Y by nlinarith)) (sq_nonneg u)).trans_eq
      (by ring)
  apply le_trans (add_le_add_left (vac_step hc hu hv) _)
  have h' := mul_le_mul_of_nonneg_left (add_le_add h hh)
    (show 0 ≤ (u-v)^2/(2*C) by positivity)
  rw [mul_add,mul_one] at h'
  exact h'.trans_eq (by field_simp; ring)

end ModularTime.Gowdy.Diagnostic
