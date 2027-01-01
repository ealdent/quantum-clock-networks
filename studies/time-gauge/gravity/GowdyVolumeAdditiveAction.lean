import GowdyVolumeAdditiveLimit

/-! # Convergence of the signed time integrals

The bound holds on any interval inside the time window, in either
orientation. The finite actions and their derivatives converge locally
uniformly to the limiting action and its derivative.
-/
noncomputable section
namespace ADM.Gowdy.VolumeAdditive
open Filter Set
open scoped Topology
set_option maxHeartbeats 600000
set_option maxRecDepth 2200

def action (S : Family) (t : ℝ) := ∫ r in (0:ℝ)..t, limit S r

def finiteAction (S : Family) (n : ℕ) [NeZero n] (t : ℝ) :=
  ∫ r in (0:ℝ)..t, S n r / n

variable {S : Family} {C : ℝ → ℝ} {t h : ℝ}

variable {ι : Type*} {u : Filter ι} {N : ι → ℕ} [∀ i, NeZero (N i)]

theorem action_zero (S : Family) : action S 0 = 0 := intervalIntegral.integral_same

theorem Near.action_deriv (a : Near S C) (t : ℝ) : HasDerivAt (action S) (limit S t) t :=
  intervalIntegral.integral_hasDerivAt_right (a.continuous.intervalIntegrable 0 t)
    a.continuous.stronglyMeasurable.stronglyMeasurableAtFilter a.continuous.continuousAt

theorem Near.action_continuous (a : Near S C) : Continuous (action S) :=
  continuous_iff_continuousAt.mpr fun t => (a.action_deriv t).continuousAt

theorem Near.finiteAction_deriv (a : Near S C) (n : ℕ) [NeZero n] (t : ℝ) :
    HasDerivAt (finiteAction S n) (S n t/n) t := by
  have hc := a.density_cont n
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem Near.interval_error (a : Near S C) (n : ℕ) [NeZero n] {s : ℝ}
    (hs : |s| ≤ h) (ht : |t| ≤ h) :
    |(∫ r in s..t, S n r / n) - ∫ r in s..t, limit S r| ≤ |t-s| * C h / n := by
  change |(∫ r in s..t, density S n r) - ∫ r in s..t, limit S r| ≤ _
  rw [← intervalIntegral.integral_sub ((a.density_cont n).intervalIntegrable s t)
    (a.continuous.intervalIntegrable s t),← Real.norm_eq_abs,
    show |t-s| * C h / n = C h / n * |t-s| by ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro r hr
  have hi := uIoc_subset_uIcc hr
  have hrh : |r| ≤ h := abs_le.mpr
    ⟨(le_min (abs_le.mp hs).1 (abs_le.mp ht).1).trans hi.1,
      hi.2.trans (max_le (abs_le.mp hs).2 (abs_le.mp ht).2)⟩
  rw [Real.norm_eq_abs]
  exact a.error n hrh

theorem Near.action_error (a : Near S C) (n : ℕ) [NeZero n] (ht : |t| ≤ h) :
    |(∫ r in (0:ℝ)..t, S n r / n) - action S t| ≤ |t| * C h / n := by
  have h₀ : |(0:ℝ)| ≤ h := (abs_zero.trans_le ((abs_nonneg _).trans ht))
  simpa only [sub_zero,action] using a.interval_error n h₀ ht

theorem Near.action_approx (a : Near S C) :
    Approximates (finiteAction S) (action S) (fun h => h * C h) := by
  intro n _ t h ht
  exact (a.action_error n ht).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (a.nonneg ((abs_nonneg _).trans ht))) (Nat.cast_nonneg _))

theorem Near.action_uniform (a : Near S C) (hN : Tendsto N u atTop) (h : ℝ) :
    TendstoUniformlyOn (fun i => finiteAction S (N i)) (action S) u (Icc (-h) h) :=
  a.action_approx.uniform hN h

theorem Near.action_locally (a : Near S C) (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly (fun i => finiteAction S (N i)) (action S) u :=
  a.action_approx.locally hN

theorem Near.action_tendsto (a : Near S C) (hN : Tendsto N u atTop) (t : ℝ) :
    Tendsto (fun i => ∫ r in (0:ℝ)..t, S (N i) r / N i) u (𝓝 (action S t)) :=
  a.action_approx.tendsto hN t

theorem Near.deriv_locally (a : Near S C) (hN : Tendsto N u atTop) :
    TendstoLocallyUniformly (fun i => deriv (finiteAction S (N i))) (deriv (action S)) u := by
  have hf (i) : deriv (finiteAction S (N i)) = density S (N i) :=
    funext fun t => (a.finiteAction_deriv (N i) t).deriv
  have he : deriv (action S) = limit S := funext fun t => (a.action_deriv t).deriv
  rw [funext hf,he]
  exact a.locally hN


#print axioms action
#print axioms finiteAction
#print axioms action_zero
#print axioms Near.action_deriv
#print axioms Near.action_continuous
#print axioms Near.finiteAction_deriv
#print axioms Near.interval_error
#print axioms Near.action_error
#print axioms Near.action_approx
#print axioms Near.action_uniform
#print axioms Near.action_locally
#print axioms Near.action_tendsto
#print axioms Near.deriv_locally
end ADM.Gowdy.VolumeAdditive
