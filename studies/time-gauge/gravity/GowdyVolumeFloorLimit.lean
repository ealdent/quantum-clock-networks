import GowdyVolumeFloorCompact

/-! # Structure of a limiting maximal subtraction action

The action is continuously differentiable with locally Lipschitz
derivative. The positive derivative is nondecreasing, and its value
at the left endpoint bounds every forward secant slope from below. -/

noncomputable section
namespace ADM.Gowdy.VolumeFloor
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

structure Limit (hbar : ℝ) (F G : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) : Prop where
  pointwise : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (f t))
  uniform : TendstoLocallyUniformly F f atTop
  rate_pointwise : ∀ t, Tendsto (fun i => G i t) atTop (𝓝 (g t))
  rate_uniform : TendstoLocallyUniformly G g atTop
  regular : Controlled hbar g
  pos : ∀ t, 0 < g t
  formula : f = primitive g

namespace Limit

variable {hbar a b : ℝ} {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
  (h : Limit hbar F G f g)

include h

theorem rate_continuous : Continuous g := h.regular.continuous

theorem rate_lip : LocallyLipschitz g := h.regular.lip

theorem mono : Monotone g := h.regular.mono

theorem upper (t : ℝ) : g t ≤ cost hbar t := h.regular.upper t

theorem growth (hab : a ≤ b) : g b ≤ Real.exp (2*(b-a)) * g a := h.regular.growth hab

theorem zero : f 0 = 0 := by
  rw [h.formula,primitive,intervalIntegral.integral_same]

theorem derivative (t : ℝ) : HasDerivAt f (g t) t := by
  rw [h.formula]
  exact intervalIntegral.integral_hasDerivAt_right
    (h.rate_continuous.intervalIntegrable 0 t)
    h.rate_continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    h.rate_continuous.continuousAt

theorem deriv_eq : deriv f = g :=
  funext fun t => (h.derivative t).deriv

theorem differentiable : Differentiable ℝ f := fun t => (h.derivative t).differentiableAt

theorem continuous : Continuous f := h.differentiable.continuous

theorem smooth : ContDiff ℝ 1 f :=
  contDiff_one_iff_deriv.mpr ⟨h.differentiable,by rw [h.deriv_eq]; exact h.rate_continuous⟩

theorem lip : LocallyLipschitz f := h.smooth.locallyLipschitz

theorem convex : ConvexOn ℝ univ f :=
  Monotone.convexOn_univ_of_deriv h.differentiable (by rw [h.deriv_eq]; exact h.mono)

theorem interval (a b : ℝ) : f b - f a = ∫ t in a..b, g t := by
  rw [h.formula,primitive,primitive]
  exact intervalIntegral.integral_interval_sub_left
    (h.rate_continuous.intervalIntegrable _ _) (h.rate_continuous.intervalIntegrable _ _)

theorem secant (hab : a ≤ b) : g a * (b-a) ≤ f b - f a ∧ f b - f a ≤ g b * (b-a) := by
  have hl : (∫ _ in a..b, g a) ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (h.rate_continuous.intervalIntegrable a b) fun _ ht => h.mono ht.1
  have hu : (∫ t in a..b, g t) ≤ ∫ _ in a..b, g b :=
    intervalIntegral.integral_mono_on hab (h.rate_continuous.intervalIntegrable a b)
      intervalIntegrable_const fun _ ht => h.mono ht.2
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at hl hu
  rw [h.interval a b]
  exact ⟨hl,hu⟩

theorem bounds (hab : a ≤ b) :
    g a * (b-a) ≤ f b - f a ∧ f b - f a ≤ cost hbar b * (b-a) :=
  ⟨(h.secant hab).1,(h.secant hab).2.trans
    (mul_le_mul_of_nonneg_right (h.upper b) (sub_nonneg.mpr hab))⟩

theorem strict : StrictMono f := fun a _ hab =>
  sub_pos.mp ((mul_pos (h.pos a) (sub_pos.mpr hab)).trans_le (h.secant hab.le).1)

end Limit

#print axioms Limit
#print axioms Limit.pointwise
#print axioms Limit.uniform
#print axioms Limit.rate_pointwise
#print axioms Limit.rate_uniform
#print axioms Limit.regular
#print axioms Limit.pos
#print axioms Limit.formula
#print axioms Limit.rate_continuous
#print axioms Limit.rate_lip
#print axioms Limit.mono
#print axioms Limit.upper
#print axioms Limit.growth
#print axioms Limit.zero
#print axioms Limit.derivative
#print axioms Limit.deriv_eq
#print axioms Limit.differentiable
#print axioms Limit.continuous
#print axioms Limit.smooth
#print axioms Limit.lip
#print axioms Limit.convex
#print axioms Limit.interval
#print axioms Limit.secant
#print axioms Limit.bounds
#print axioms Limit.strict

end ADM.Gowdy.VolumeFloor
