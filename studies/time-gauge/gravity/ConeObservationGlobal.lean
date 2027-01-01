import ConeObservationLocal

/-! # Differentiating the total energy on compact spatial strips -/
noncomputable section
namespace ADM.Cone.KG.Observe
open MeasureTheory Set Filter
open scoped Interval Topology RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000

variable {v : ℝ} {U : ℝ × ℝ → ℝ} {g : Field}

/-- A fixed interval contains the support and both first derivatives
throughout an open time neighborhood. -/
theorem window (hg : Supported g) (t : ℝ) :
    ∃ R : ℝ, ∀ u x : ℝ, |u| < |t|+1 → R ≤ |x| →
      g (u,x) = 0 ∧ dt g (u,x) = 0 ∧ dx g (u,x) = 0 := by
  obtain ⟨A,hA⟩ := hg (|t|+1)
  refine ⟨A+1, fun u x hu hx => ?_⟩
  have hx' : A < |x| := by linarith
  have et : (fun s => g (s,x)) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hu)] with s hs
    exact hA s x (le_of_lt hs) hx'
  have ex : (fun y => g (u,y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx')] with y hy
    exact hA u y hu.le hy
  exact ⟨hA u x hu.le hx', et.deriv_eq.trans (deriv_const _ _),
    ex.deriv_eq.trans (deriv_const _ _)⟩

theorem level_integrable (hu : Regular U) (hg : Solves v U g) (t : ℝ) :
    Integrable (fun x => level v U g (t,x)) := by
  have hc : Continuous (fun x => level v U g (t,x)) :=
    (level_cont hu hg).comp (continuous_const.prodMk continuous_id)
  obtain ⟨R,hR⟩ := window hg.support t
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R))
  intro x hx
  have hx' : R ≤ |x| := le_of_not_ge fun h => hx (abs_le.mp h)
  obtain ⟨h₁,h₂,h₃⟩ := hR t x (by linarith) hx'
  simp [level, h₁, h₂, h₃]

private theorem compact_integral {f : ℝ → ℝ} {R : ℝ} (h : ∀ x : ℝ, R ≤ |x| → f x = 0) :
    (∫ x in -R..R, f x) = ∫ x : ℝ, f x := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro x hx
  have h' := abs_lt.mp (lt_of_not_ge fun h' => hx (h x h'))
  exact ⟨h'.1,h'.2.le⟩

theorem energy_deriv (hu : Regular U) (hg : Solves v U g) (t : ℝ) :
    HasDerivAt (energy v U g) (∫ x, drift U g (t,x)) t := by
  obtain ⟨R,hR⟩ := window hg.support t
  have ht : |t| < |t|+1 := by linarith
  have he : energy v U g =ᶠ[𝓝 t] fun u => ∫ x in -R..R, level v U g (u,x) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds ht)] with u hu'
    symm
    apply compact_integral
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hR u x hu' hx
    simp [level, h₁, h₂, h₃]
  have hs : (∫ x in -R..R, drift U g (t,x)) = ∫ x, drift U g (t,x) := by
    apply compact_integral
    intro x hx
    simp [drift, (hR t x ht hx).1]
  have hb (x : ℝ) (hx : R ≤ |x|) : boundary v g (t,x) = 0 := by
    simp [boundary, (hR t x ht hx).2.1]
  have hd : Continuous (fun x => divergence v g (t,x)) :=
    (divergence_cont hg).comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun x => drift U g (t,x)) :=
    (drift_cont hu hg).comp (continuous_const.prodMk continuous_id)
  have hdiv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => boundary_deriv hg t x) (hd.intervalIntegrable (-R) R)
  have h := Energy.moving_real (level_cont hu hg)
    ((divergence_cont hg).add (drift_cont hu hg)) (level_deriv hu hg)
    (hasDerivAt_const t (-R)) (hasDerivAt_const t R)
  simp only [zero_mul, add_zero, sub_zero] at h
  rw [intervalIntegral.integral_add (hd.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    hdiv, hb R (le_abs_self _), hb (-R) (by rw [abs_neg]; exact le_abs_self _), sub_zero,
    zero_add, hs] at h
  exact h.congr_of_eventuallyEq he

theorem energy_bound (hu : Regular U) (hg : Solves v U g) (t : ℝ) :
    |deriv (energy v U g) t| ≤ 3 * energy v U g t := by
  have he := (level_integrable hu hg t).const_mul (3:ℝ)
  rw [(energy_deriv hu hg t).deriv, energy, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le he
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact drift_bound hu v g t x)

#print axioms window
#print axioms level_integrable
#print axioms energy_deriv
#print axioms energy_bound
end ADM.Cone.KG.Observe
