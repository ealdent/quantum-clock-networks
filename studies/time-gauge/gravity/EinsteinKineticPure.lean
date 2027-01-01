import EinsteinKineticTrace
import EinsteinKineticVolume

/-! Pointwise two-sided cubic limits for both mixed-index trace
invariants of the actual time velocity. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def upper (h k : Tensor R) (t : ℝ) := act (g (lift h t)).b (velocity h k t)

theorem cubic_test {f u : ℝ → R} (e : ∀ᶠ t in 𝓝 (0:ℝ), f t = T t ^ 2 * u t)
    (hu : JetVariation u 0) (x : Point) :
    Tendsto (fun t : ℝ => (eval x (f t) - t^2 * eval x (u 0)) / t^3)
      (𝓝[≠] 0) (𝓝 0) := by
  have d := hu.base.pointwise x
  rw [map_zero] at d
  refine (hasDerivAt_iff_tendsto_slope.mp d).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds e,self_mem_nhdsWithin] with t he ht
  change t ≠ 0 at ht
  rw [slope_def_field,sub_zero,he,map_mul,map_pow,show eval x (T t) = t from (eval x).commutes _]
  field_simp

theorem trace_cubic {h k : Tensor R} (hh : PhysicalTT h) (hk : PhysicalTT k) (x : Point) :
    Tendsto (fun t : ℝ => eval x (diag (upper h k t)) / t^3) (𝓝[≠] 0) (𝓝 0) := by
  have e : ∀ᶠ t in 𝓝 (0:ℝ), diag (upper h k t) = T t ^ 2 * diag (correction h k t) := by
    filter_upwards [upper_factor hh k] with t ht
    rw [upper,ht,trace_mul,trace_add,trace_mul,zero_trace hk,zero_add,pow_two,mul_assoc]
  simpa only [trace_correction,map_zero,mul_zero,sub_zero] using cubic_test e (trace_jet hh k) x

theorem square_cubic {h : Tensor R} (hh : PhysicalTT h) (k : Tensor R) (x : Point) :
    Tendsto (fun t : ℝ => (eval x (diag (act (upper h k t) (upper h k t))) -
      t^2 * eval x (diag (act k k))) / t^3) (𝓝[≠] 0) (𝓝 0) := by
  have e : ∀ᶠ t in 𝓝 (0:ℝ), diag (act (upper h k t) (upper h k t)) =
      T t ^ 2 * diag (act (k + T t • correction h k t) (k + T t • correction h k t)) := by
    filter_upwards [upper_factor hh k] with t ht
    rw [upper,ht,scale_act,act_scale,trace_mul,trace_mul,pow_two,mul_assoc]
  simpa only [T_zero,zero_smul,add_zero] using cubic_test e (norm_jet hh k) x

#print axioms trace_cubic
#print axioms square_cubic
end ADM.Quantum.EinsteinKinetic
