import HJCharacteristic
import HJQuadraticLimit

/-!
# Extracting the actual quadratic coefficient of the shifted ADM symbol

The variation is the admissible metric line near zero. At a critical
configuration of the integrated curvature and gradient potential, its
value also vanishes by dilation. The kinetic metric needs only continuity
there, since the momentum carries one power of the amplitude.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 850000

private theorem line_value (z : Q) (v : Fields J) (t : ℝ)
    (ht : z.val + t • project region.flip v ∈ region.carrier) :
    (region.move z v t).val = z.val + t • project region.flip v := by
  rw [Region.move, dif_pos ht]

private theorem line_shift (z : Q) (v : Fields J) (t : ℝ)
    (ht : z.val + t • project region.flip v ∈ region.carrier) :
    (fun u => region.move z v u) =ᶠ[𝓝 t]
      (fun u => region.move (region.move z v t) v (u-t)) := by
  have d : Tendsto (fun u => u-t) (𝓝 t) (𝓝 0) := by
    simpa using ((continuous_id.sub (continuous_const (y := t))).tendsto t)
  filter_upwards [d.eventually (region.near _ (region.move z v t).property v)] with u hu
  have e : (region.move z v t).val + (u-t) • project region.flip v =
      z.val + u • project region.flip v := by
    rw [line_value z v t ht, add_assoc, ← add_smul, add_sub_cancel]
  apply Subtype.ext
  rw [line_value _ _ _ hu, e]
  exact line_value _ _ _ (e ▸ hu)

theorem line_derivative (a : Integrated) (z : Q) (v : Fields J) :
    ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt (fun r => a.val (region.move z v r))
      (pairing (momentumAt (region.move z v t) a) v) t := by
  filter_upwards [region.near z.val z.property v] with t ht
  have d := (momentumAt_deriv (region.move z v t) a v).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  rw [mul_one] at d
  exact d.congr_of_eventuallyEq ((line_shift z v t ht).fun_comp a.val)

theorem curvature_critical_value {z : Q} (hz : momentumAt z (curvature 1) = 0) :
    (curvature 1).val z = 0 := by
  have e := congrFun (congrArg Subtype.val (scale_curvature 1)) z
  rw [scaleAt, directionAt_eval, hz, map_zero, LinearMap.zero_apply,
    Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul] at e
  linarith

theorem curvature_limit {z : Q} (hz : momentumAt z (curvature 1) = 0) (v : Fields J) :
    Tendsto (fun t => (curvature 1).val (region.move z v t) / t^2) (𝓝[≠] 0)
      (𝓝 (pairing (hessianAt z (curvature 1) v) v / 2)) := by
  refine quadratic_limit (line_derivative (curvature 1) z v)
    (hessianAt_deriv z (curvature 1) v v) ?_ ?_
  · rw [Region.start, curvature_critical_value hz]
  · rw [Region.start, hz, map_zero, LinearMap.zero_apply]

theorem kinetic_tendsto (z : Q) (v p : Fields J) :
    Tendsto (fun t => pairing p ((kernel 1).A (region.move z v t) p))
      (𝓝 0) (𝓝 (pairing p ((kernel 1).A z p))) := by
  have e := (region.field_pair_deriv z (region.formLine p)
    ((kernel 1).act (region.formLine p)) v).continuousAt
  simp_rw [ContinuousAt, (kernel 1).read, Region.read_line, Region.start] at e
  exact e

theorem movingADM_limit {Λ c : ℝ} (hc : c^2 = 16*Λ/3) {z : Q}
    (hz : momentumAt z (curvature 1) = 0) (v p : Fields J) :
    Tendsto (fun t : ℝ => movingADM Λ c (region.move z v t) (t • p) / t^2)
      (𝓝[≠] 0) (𝓝 (pairing p ((kernel 1).A z p) +
        pairing (hessianAt z (curvature 1) v) v / 2)) := by
  have h := ((kinetic_tendsto z v p).mono_left nhdsWithin_le_nhds).add (curvature_limit hz v)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have tn : t ≠ 0 := ht
  rw [movingADM_eq hc, map_smul pairing, LinearMap.smul_apply, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, add_div, ← mul_assoc, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 tn)]

#print axioms line_derivative
#print axioms curvature_critical_value
#print axioms curvature_limit
#print axioms kinetic_tendsto
#print axioms movingADM_limit
end ADM.Quantum.HJ
