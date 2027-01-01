import RadialTTBound

/-! # Saturation of the positive action forces the decaying profile -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

variable {f : ℝ → ℝ}

theorem radial_law (hk : 0 < k) (hr : 0 < r) :
    dU k r = -(r^2 * coefficient k r * U k r) := by
  have h := coefficient_eq hk hr
  rw [div_eq_iff (mul_ne_zero (pow_ne_zero 2 hr.ne') (U_pos hk hr).ne'),deriv_U] at h
  linear_combination -h

theorem no_defect (hk : 0 < k) (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 (boundary k f a))) (hr : a < r) :
    deriv f r = -(r^2 * coefficient k r * f r) := by
  have eq : cost k a f =ᶠ[𝓝 r] fun _ => boundary k f a := by
    filter_upwards [lt_mem_nhds hr] with y hy
    have hp := ha.trans hy
    apply le_antisymm (cost_le hk ha h hl hp)
    rw [← cost_start]
    exact cost_mono hk ha h ha hp hy.le
  have e := (cost_rate hk ha h (ha.trans hr)).unique
    ((hasDerivAt_const r (boundary k f a)).congr_of_eventuallyEq eq)
  rw [defect,div_eq_zero_iff] at e
  exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp
    (e.resolve_right (pow_ne_zero 2 (ha.trans hr).ne')))

theorem ratio_rate (hk : 0 < k) (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 (boundary k f a))) (hr : a < r) :
    HasDerivAt (fun y => f y / U k y) 0 r := by
  have hp := ha.trans hr
  convert (h.diff r hp).hasDerivAt.div (rate k r) (U_pos hk hp).ne' using 1
  rw [no_defect hk ha h hl hr,radial_law hk hp]
  ring

theorem unique_minimizer (hk : 0 < k) (ha : 0 < a) (h : Smooth f)
    (hl : Tendsto (action k a f) atTop (𝓝 (boundary k f a))) (hr : a ≤ r) :
    f r = f a / U k a * U k r := by
  let F (s : ℝ) := f s / U k s
  have hp := ha.trans_le hr
  have ht : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
    ((h.diff a ha).continuousAt.div (rate k a).continuousAt (U_pos hk ha).ne').tendsto.mono_left
      nhdsWithin_le_nhds
  apply (div_eq_iff (U_pos hk hp).ne').mp
  rcases hr.eq_or_lt with he|he
  · rw [he]
  have u : DifferentiableOn ℝ F (Ioi a) :=
    fun _ hx => (ratio_rate hk ha h hl hx).differentiableAt.differentiableWithinAt
  have e : Tendsto F (𝓝[>] a) (𝓝 (F r)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi u
      (fun _ hx => (ratio_rate hk ha h hl hx).deriv) he hy
  exact tendsto_nhds_unique e ht

#print axioms no_defect
#print axioms unique_minimizer

end ADM.Quantum.HJ.RadialTT
