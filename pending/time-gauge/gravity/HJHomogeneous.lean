import HJRescale

/-! # Exact scaling for the phase and its first two tested derivatives

A dilation eigenvalue is integrated along the admissible positive
rescaling curve. Then one differentiates the identity itself in the
tested field directions, rescaling the metric increments with q.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (a : Integrated) (s : ℝ) (z : Q)

theorem dilation_deriv :
    HasDerivAt (fun t => a.val (rescale t z)) ((scaleAt a).val (rescale s z)) s := by
  have hd : HasDerivAt (fun r => Real.exp (r-s)-1) 1 s := by
    simpa only [id_eq, sub_self, Real.exp_zero, one_mul] using
      (((hasDerivAt_id' s).sub_const s).exp.sub_const 1)
  have d := momentumAt_deriv (rescale s z) a (metricDilation.X (rescale s z))
  have h := d.comp_of_eq s hd (by rw [sub_self, Real.exp_zero, sub_self])
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  exact (dilation_path s z).fun_comp a.val

variable {a} {r : ℝ} (ha : scaleAt a = r • a)
include ha

theorem finite_weight :
    a.val (rescale s z) = Real.exp (r*s) * a.val z := by
  have h (t : ℝ) : HasDerivAt (fun x => Real.exp (-(r*x)) * a.val (rescale x z)) 0 t := by
    have d := dilation_deriv a t z
    rw [ha, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at d
    have e := (((hasDerivAt_id' t).const_mul r).neg.exp).mul d
    convert e using 1
    ring
  have e := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) s 0
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, rescale_zero, Real.exp_neg] at e
  rw [← e, mul_inv_cancel_left₀ (Real.exp_pos _).ne']

theorem finite_momentum (v : Fields J) :
    region.calculus.pair (momentumAt (rescale s z) a) (stretch s v) =
      Real.exp (r*s) * region.calculus.pair (momentumAt z a) v := by
  have h := (momentumAt_deriv z a v).const_mul (Real.exp (r*s))
  have e : (fun t => a.val (region.calculus.vary (rescale s z) (stretch s v) t)) =ᶠ[𝓝 0]
      (fun t => Real.exp (r*s) * a.val (region.calculus.vary z v t)) := by
    filter_upwards [stretch_move s z v] with t ht
    rw [← ht, finite_weight s _ ha]
  exact (momentumAt_deriv _ a _).unique (h.congr_of_eventuallyEq e)

theorem finite_hessian (v w : Fields J) :
    region.calculus.pair (hessianAt (rescale s z) a (stretch s v)) (stretch s w) =
      Real.exp (r*s) * region.calculus.pair (hessianAt z a v) w := by
  have h := (hessianAt_deriv z a v w).const_mul (Real.exp (r*s))
  have e : (fun t => region.calculus.pair
      (momentumAt (region.calculus.vary (rescale s z) (stretch s v) t) a) (stretch s w)) =ᶠ[𝓝 0]
      (fun t => Real.exp (r*s) * region.calculus.pair (momentumAt (region.calculus.vary z v t) a) w) := by
    filter_upwards [stretch_move s z v] with t ht
    rw [← ht, finite_momentum s _ ha]
  exact (hessianAt_deriv _ a _ _).unique (h.congr_of_eventuallyEq e)

theorem zero_stays (h : momentumAt z a = 0) : momentumAt (rescale s z) a = 0 := by
  apply region.calculus.separates
  intro v
  have he := finite_momentum s z ha (stretch (-s) v)
  rw [stretch_neg, h, map_zero, LinearMap.zero_apply, mul_zero] at he
  exact he

#print axioms dilation_deriv
#print axioms finite_weight
#print axioms finite_momentum
#print axioms finite_hessian
#print axioms zero_stays
end ADM.Quantum.HJ
