import TensorCubicSource
import TensorFormKernel

/-! # Uniqueness of the decaying primitive and the finite cubic boundary term -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable (T : Triple) {c : ℝ} {z : ℂ}

theorem regular (h : 0 ≤ z.re) : denominator T z ≠ 0 :=
  mul_ne_zero (mul_ne_zero (TensorForm.denominator_ne h T.hx.le)
    (TensorForm.denominator_ne h T.hy.le)) (TensorForm.denominator_ne h T.hz.le)

theorem nonzero (h : 0 ≤ z.re) : packet T z ≠ 0 := by
  rw [combined]
  exact mul_ne_zero (regular T h) (Complex.exp_ne_zero _)

theorem unique_end (f : ℝ → ℂ)
    (h : ∀ r : ℝ, 0 < r → HasDerivAt f (-packet T r/(r:ℂ)^2) r)
    (he : Tendsto f atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) : f r = integral T r := by
  let g (x : ℝ) := f x - integral T x
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt g 0 x := by
    have e := (h x hx).sub (integral_rate T (Complex.ofReal_ne_zero.mpr hx.ne')).comp_ofReal
    rwa [sub_self] at e
  have k : DifferentiableOn ℝ g (Ioi 0) :=
    fun x hx => (d x hx).differentiableAt.differentiableWithinAt
  have a : Tendsto g atTop (𝓝 (g r)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi k
      (fun _ hu => (d _ hu).deriv) hr hx
  have b := he.sub (end_decay T)
  rw [sub_zero] at b
  exact sub_eq_zero.mp (tendsto_nhds_unique a b)

def subtracted (z : ℂ) :=
  (-(T.shape:ℂ) + (T.slope-T.pairs:ℂ)*z - T.prod*z^2) / denominator T z

theorem finite_value (h : 0 ≤ z.re) (hz : z ≠ 0) :
    ratio T z - 1/z = subtracted T z := by
  have hd := regular T h
  rw [ratio,numerator,subtracted,Triple.shape,Complex.ofReal_sub]
  field_simp
  rw [polynomial]
  ring

theorem at_zero : subtracted T 0 = -(T.shape:ℂ) := by
  simp [subtracted,denominator]

theorem finite_limit : Tendsto (fun z => ratio T z - 1/z)
    (𝓝[{z : ℂ | 0 ≤ z.re ∧ z ≠ 0}] 0) (𝓝 (-(T.shape:ℂ))) := by
  have e : ContinuousAt (subtracted T) 0 := by
    have hd := regular T (z := 0) le_rfl
    unfold subtracted
    exact ContinuousAt.div (by fun_prop) (by unfold denominator; fun_prop) hd
  rw [← at_zero]
  refine (e.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using (finite_value T hu.1 hu.2).symm

#print axioms unique_end
#print axioms finite_value
#print axioms finite_limit

end ADM.Quantum.HJ.TensorCubic
