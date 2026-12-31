import SliceFamilyDerivativeSlope

/-! # Arbitrarily many operator-norm time derivatives over a compact parameter range -/
noncomputable section
namespace ADM.Slice.Family
open Filter Set Pair Shift
open scoped Topology ContDiff BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

namespace Sampled
variable {K : Set ℝ} (hK : IsCompact K) (d : ℝ → ℝ)
    (hd : Continuous d) (hm : ∀ r, d r ∈ K) {f : ℝ × ℝ → ℝ}

/-- The time direction is the second coordinate. -/
def rate (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0,1)

theorem rate_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rate f) :=
  (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem rate_deriv (hf : ContDiff ℝ ∞ f) (r t : ℝ) :
    HasDerivAt (fun s => f (r,s)) (rate f (r,t)) t :=
  ((contDiff_infty_iff_fderiv.mp hf).1 (r,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t r).prodMk (hasDerivAt_id' t))

include hK hm in
private theorem cap (hf : Continuous f) (t : ℝ) :
    ∃ C : ℝ, ∀ r, |f (d r,t)| ≤ C := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f := fun r => f (r,t))
    (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  exact ⟨C, fun r => by simpa only [Real.norm_eq_abs] using hC (d r) (hm r)⟩

include hK hd hm in
/-- There is a bounded symbol representing the rate at every time, in
the same family of jointly smooth scalar symbols over the compact band. -/
theorem lift_rate (hf : ContDiff ℝ ∞ f) (Y : ℝ → ℝ →ᵇ ℂ)
    (he : ∀ t r, Y t r = (f (d r,t) : ℂ)) :
    ∃ Z : ℝ → ℝ →ᵇ ℂ, (∀ t r, Z t r = (rate f (d r,t) : ℂ)) ∧
      ∀ t, HasDerivAt (fun s => multiplier (Y s)) (multiplier (Z t)) t := by
  have hc := (rate_smooth hf).continuous
  let Z := fun t : ℝ => realSymbol (fun r => rate f (d r,t))
    (hc.comp (hd.prodMk continuous_const)) (cap hK d hm hc t)
  have hz : ∀ t r, Z t r = (rate f (d r,t) : ℂ) := fun _ _ => rfl
  refine ⟨Z,hz,?_⟩
  exact norm_rate Y Z (fun r t => f (d r,t)) (fun r t => rate f (d r,t)) he hz
    (fun r t => rate_deriv hf (d r) t) (Direct.meter_continuous hK d hm (rate f) hc Z hz)

include hK hd hm in
theorem smooth (hf : ContDiff ℝ ∞ f) (Y : ℝ → ℝ →ᵇ ℂ)
    (he : ∀ t r, Y t r = (f (d r,t) : ℂ)) :
    ContDiff ℝ ∞ (fun s => multiplier (Y s)) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing f Y with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact Direct.meter_continuous hK d hm f hf.continuous Y he
  | succ n ih =>
    obtain ⟨Z,hZ,hD⟩ := lift_rate hK d hd hm hf Y he
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (hD t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun s => multiplier (Y s)) = fun s => multiplier (Z s)
      from funext fun t => (hD t).deriv]
    exact ih (rate_smooth hf) Z hZ

#print axioms rate_smooth
#print axioms rate_deriv
#print axioms lift_rate
#print axioms smooth
end Sampled
end ADM.Slice.Family
