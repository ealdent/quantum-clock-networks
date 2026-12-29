import ConeWKBIntegral
import ConeHilbertContinuity

/-! # The approximation estimate in the spatial Hilbert space

The difference lies in L² without an L² hypothesis on the start. If the
start lies in L² too, both exact and approximate waves do so at every
time in the slab. The phase is then an ordinary unitary scalar. -/
noncomputable section
namespace ADM.Cone.Volume.WKB
open KG KG.Observe Set MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 980000

variable {c k T M V : ℝ} {f : Field} {J K : ℝ → ℝ}

theorem Envelope.error_mem (h : Envelope c k T f) (b : Bounds T f J K)
    (hm : 0 < M) (hc : c ≠ 0) (hV : V ∈ Icc 1 T) :
    MemLp (error M c k f V) 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq_norm (h.error_continuous hm hV.1).aestronglyMeasurable).mpr
    (h.integral_bound b hm hc hV).1

theorem Envelope.L2_bound (h : Envelope c k T f) (b : Bounds T f J K)
    (hm : 0 < M) (hc : c ≠ 0) (hV : V ∈ Icc 1 T) :
    ‖(h.error_mem b hm hc hV).toLp (error M c k f V)‖ ≤ constant c T J K / M := by
  let H := (h.error_mem b hm hc hV).toLp (error M c k f V)
  have he : ‖H‖^2 = ∫ x, ‖error M c k f V x‖^2 := by
    rw [H_norm_sq]
    apply integral_congr_ae
    filter_upwards [(h.error_mem b hm hc hV).coeFn_toLp] with x hx
    exact congrArg (fun z : ℂ => ‖z‖^2) hx
  have hs := h.sqrt_bound b hm hc hV
  rw [← he, Real.sqrt_sq (norm_nonneg _)] at hs
  exact hs

private theorem step {u w : ℝ → ℂ} {C : ℝ}
    (hd : ∀ t : ℝ, HasDerivAt u (w t) t) (hC : 0 ≤ C)
    (hb : ∀ t ∈ Icc 1 T, ‖w t‖ ≤ C) (hV : V ∈ Icc 1 T) :
    ‖u V‖ ≤ ‖u 1‖ + C * (T-1) := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f := u) (f' := w)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t ht => hb t (Ico_subset_Icc_self ht)) V hV
  have hk := he.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hV.2 1) hC)
  linarith [norm_sub_norm_le (u V) (u 1)]

theorem Envelope.point_bound (h : Envelope c k T f) (b : Bounds T f J K)
    (hV : V ∈ Icc 1 T) (x : ℝ) :
    ‖f (V,x)‖ ≤ ‖start f x‖ + (Real.sqrt (J x) + Real.sqrt (K x)*(T-1)) * (T-1) := by
  have hT : 1 ≤ T := hV.1.trans hV.2
  have hj := Real.sqrt_le_sqrt (b.initial x)
  rw [Real.sqrt_sq (norm_nonneg _)] at hj
  have hk (t : ℝ) (ht : t ∈ Icc 1 T) :
      ‖dt (dt (extend f)) (t,x)‖ ≤ Real.sqrt (K x) := by
    rw [extend_dtt f ht.1]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (b.forcing t ht x)
  have hf := extend_c2 h.smooth
  have hd (t : ℝ) (ht : t ∈ Icc 1 T) :
      ‖dt (extend f) (t,x)‖ ≤ Real.sqrt (J x) + Real.sqrt (K x) * (T-1) := by
    have hh := step (fun u => has_dtt hf u x) (Real.sqrt_nonneg _) hk ht
    rw [extend_dt f le_rfl] at hh
    exact hh.trans (add_le_add_right hj _)
  have hn := add_nonneg (Real.sqrt_nonneg (J x))
    (mul_nonneg (Real.sqrt_nonneg (K x)) (sub_nonneg.mpr hT))
  have hu := step (fun u => has_dt hf u x) hn hd hV
  rw [extend_eq f hV.1,extend_eq f le_rfl] at hu
  exact hu

private theorem sqrt_mem (hj : Integrable J) (hn : ∀ x, 0 ≤ J x) :
    MemLp (fun x => Real.sqrt (J x)) 2 (volume : Measure ℝ) := by
  have hm : AEStronglyMeasurable (fun x => Real.sqrt (J x)) (volume : Measure ℝ) :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hj.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hn _)] using hj

theorem Envelope.envelope_mem (h : Envelope c k T f) (b : Bounds T f J K)
    (hi : MemLp (start f) 2 (volume : Measure ℝ)) (hV : V ∈ Icc 1 T) :
    MemLp (fun x => f (V,x)) 2 (volume : Measure ℝ) := by
  have hj := sqrt_mem b.integrableJ b.nonnegJ
  have hk := sqrt_mem b.integrableK (b.nonnegK (hV.1.trans hV.2))
  have he : Continuous (fun x => f (V,x)) := by
    simp_rw [← extend_eq f hV.1]
    exact (extend_c2 h.smooth).continuous.comp (continuous_const.prodMk continuous_id)
  exact (hi.norm.add ((hj.add (hk.mul_const (T-1))).mul_const (T-1))).mono'
    he.aestronglyMeasurable (Eventually.of_forall (h.point_bound b hV))

theorem Envelope.exact_mem (h : Envelope c k T f) (b : Bounds T f J K)
    (hi : MemLp (start f) 2 (volume : Measure ℝ)) (hm : 0 < M) (hc : c ≠ 0)
    (hV : V ∈ Icc 1 T) :
    MemLp (fun x => exactWave M c k f (V,x)) 2 (volume : Measure ℝ) := by
  have he := (h.error_mem b hm hc hV).add
    ((h.envelope_mem b hi hV).const_mul (phase M c V))
  rw [show error M c k f V + (fun x => phase M c V * f (V,x)) =
    fun x => exactWave M c k f (V,x) by ext x; simp [error, approx]] at he
  exact he

#print axioms Envelope.L2_bound
#print axioms Envelope.point_bound
#print axioms Envelope.envelope_mem
#print axioms Envelope.exact_mem
end ADM.Cone.Volume.WKB
