import GowdyUVBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Squeeze at the zero-area endpoint

The unscaled canonical energy controls momentum backwards to zero.
In logarithmic time this gives a Lipschitz bound for q and the
rescaled displacement √t q therefore tends to zero. -/
noncomputable section
namespace ADM.Gowdy.Singular
open UV Filter Set Real
open scoped Topology
set_option maxHeartbeats 900000

variable {k s t : ℝ}

/-- The positive energy of one unscaled mode, without a factor of 1/2. -/
def energy (f : Mode k) (t : ℝ) := f.p t ^ 2 + k^2 * t^2 * f.q t ^ 2

theorem energy_deriv (f : Mode k) (ht : 0 < t) :
    HasDerivAt (energy f) (2*k^2*t*f.q t^2) t := by
  convert ((f.dp ht).pow 2).add ((((hasDerivAt_id' t).pow 2).const_mul (k^2)).mul
    ((f.dq ht).pow 2)) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  field_simp
  ring

theorem energy_mono (f : Mode k) : MonotoneOn (energy f) (Ioi 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (fun _ hx => (energy_deriv f hx).continuousAt.continuousWithinAt)
    (fun _ hx => (energy_deriv f (interior_subset hx)).hasDerivWithinAt) ?_
  intro u hu
  have hp : 0 < u := interior_subset hu
  positivity

theorem p_bound (f : Mode k) (ht : 0 < t) (hu : t ≤ 1) :
    ‖f.p t‖ ≤ √(energy f 1) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤ k^2*t^2*f.q t^2))
    (energy_mono f ht (mem_Ioi.mpr zero_lt_one) hu)

theorem q_bound (f : Mode k) (ht : 0 < t) (hu : t ≤ 1) :
    ‖f.q t - f.q 1‖ ≤ √(energy f 1) * ‖log t‖ := by
  have hd (u : ℝ) (_ : u ∈ Iic (0:ℝ)) :
      HasDerivWithinAt (f.q ∘ exp) (f.p (exp u)) (Iic 0) u := by
    have h := (f.dq (exp_pos u)).comp u (Real.hasDerivAt_exp u)
    rw [div_mul_cancel₀ _ (exp_pos u).ne'] at h
    exact h.hasDerivWithinAt
  have he := (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun u hu => p_bound f (exp_pos u) (exp_le_one_iff.mpr hu)) (right_mem_Iic)
    (show log t ∈ Iic 0 from log_nonpos ht.le hu)
  simpa only [Function.comp_apply,exp_log ht,exp_zero,sub_zero] using he

theorem scaled_displacement (f : Mode k) : Tendsto (y f) (𝓝[>] 0) (𝓝 0) := by
  have hs : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hl : Tendsto (fun t : ℝ => log t * √t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow] using
      tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : 0 < (1:ℝ)/2)
  have hc : Tendsto (fun t => √(energy f 1) * ‖log t * √t‖ + ‖f.q 1‖ * ‖√t‖)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hl.norm.const_mul (√(energy f 1))).add (hs.norm.const_mul ‖f.q 1‖)
  refine squeeze_zero_norm' ?_ hc
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t ht
  rw [y,norm_mul,norm_mul]
  have h := (norm_le_norm_sub_add (f.q t) (f.q 1)).trans
    (add_le_add_right (q_bound f ht.1 ht.2) _)
  calc
    _ ≤ ‖√t‖ * (√(energy f 1) * ‖log t‖ + ‖f.q 1‖) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by ring

theorem scaled_position (k s : ℝ) :
    Tendsto (fun t => (scaled k s t).position) (𝓝[>] 0) (𝓝 0) := by
  simpa only [scaled,Step.position,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] using
    ((scaled_displacement (launch k s 1 0)).pow 2).add
      ((scaled_displacement (launch k s 0 1)).pow 2)

#print axioms energy_deriv
#print axioms energy_mono
#print axioms q_bound
#print axioms scaled_displacement
#print axioms scaled_position
end ADM.Gowdy.Singular
