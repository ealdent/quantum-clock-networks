import HJMiniProbe
import HJMiniChart

/-!
# Tangents of the normalized chart

Derivatives in the fields are tested against all fixed covectors. For
dilation eigenfunctionals the exact derivative is proved as well.
-/

noncomputable section
namespace ADM.Quantum.HJ.Mini
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

variable (α : ℝ) {v : Fields J} (hv : UnitTensor v)

theorem shape_deriv_homogeneous (v : Fields J) {a : Integrated} {r : ℝ}
    (ha : scaleAt a = r • a) :
    ∀ᶠ u : ℝ in 𝓝 0, HasDerivAt (fun t => a.val (point α v t))
      (pairing (momentumAt (point α v u) a) (shapeVector α v u)) u := by
  filter_upwards [line_derivative a background v, factor_deriv α v] with u hx hf
  have he : pairing (momentumAt (point α v u) a) (metricDilation.X (point α v u)) =
      r * a.val (point α v u) := congrFun (congrArg Subtype.val ha) _
  have hw : pairing (momentumAt (point α v u) a) (stretch (factor α v u) v) =
      Real.exp (r * factor α v u) * pairing (momentumAt (raw v u) a) v :=
    finite_momentum _ _ ha _
  rw [shapeVector, map_add, map_smul, smul_eq_mul, he, hw]
  simp only [point, finite_weight _ _ ha, raw]
  convert ((hf.const_mul r).exp.mul hx) using 1
  ring

include hv

theorem raw_near :
    ∀ᶠ u : ℝ in 𝓝 0, (raw v u).val = background.val + u • v := by
  filter_upwards [region.near _ background.property v] with u hu
  rw [raw, Region.move, dif_pos hu]
  exact congrArg (fun w => background.val + u • w) hv.projected

theorem raw_pure (u : ℝ) : (raw v u).val none = 0 := by
  unfold raw Region.move
  split
  · change background.val none + u • (project region.flip v) none = 0
    rw [hv.projected, hv.pure, smul_zero, add_zero]
    rfl
  · rfl

theorem point_metric (u : ℝ) : metricDilation.X (point α v u) = (point α v u).val := by
  rw [dilation_X]
  funext j
  rcases j with _ | ⟨i,j⟩
  · exact (raw_pure hv u).symm
  · rfl

theorem point_field (u : ℝ) :
    (point α v u).val = Real.exp (factor α v u) • (raw v u).val := by
  rw [point, rescale_val, pure_stretch _ (raw_pure hv u)]

theorem point_scale_test (u : ℝ) (p : Fields J) :
    HasDerivAt (fun β => pairing p (point β v u).val)
      (pairing p (scaleVector (point α v u))) α := by
  have d : HasDerivAt (fun β => factor β v u) 2 α := by
    simpa only [factor, mul_one] using
      (((hasDerivAt_id' α).const_mul 2).sub_const (2/3 * Real.log (volume.val (raw v u))))
  simp only [scaleVector, point_metric _ hv, point_field _ hv, map_smul, smul_eq_mul]
  convert d.exp.mul_const (pairing p (raw v u).val) using 1
  ring

theorem point_shape_test :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ p : Fields J,
      HasDerivAt (fun t => pairing p (point α v t).val) (pairing p (shapeVector α v u)) u := by
  filter_upwards [(raw_near hv).eventually_nhds, factor_deriv α v] with u he hf p
  have h := hf.exp.mul (((hasDerivAt_id' u).mul_const (pairing p v)).const_add
    (pairing p background.val))
  have e : (fun t => pairing p (point α v t).val) =ᶠ[𝓝 u] (fun t =>
      Real.exp (factor α v t) * (pairing p background.val + t * pairing p v)) := by
    filter_upwards [he] with t ht
    rw [point_field α hv, ht, map_smul, smul_eq_mul, map_add, map_smul, smul_eq_mul]
  rw [shapeVector, pure_stretch _ hv.pure, point_metric α hv, point_field α hv, he.self_of_nhds]
  simp only [map_add, map_smul, smul_eq_mul]
  convert h.congr_of_eventuallyEq e using 1
  ring

theorem shapeVector_zero : shapeVector α v 0 = stretch (2*α) v := by
  have h : rate v 0 = 0 := by rw [rate, raw, Region.start, hv.tangent, zero_div, mul_zero]
  rw [shapeVector, factor_zero, h, zero_smul, add_zero]

#print axioms shape_deriv_homogeneous
#print axioms raw_near
#print axioms point_field
#print axioms point_scale_test
#print axioms point_shape_test
#print axioms shapeVector_zero

end ADM.Quantum.HJ.Mini
