import EinsteinKineticDet

/-! Actual volume density along the TT path. We need its normalized
second coefficient and its derivative, since it multiplies a nonzero
homogeneous background. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

open Wheeler

def recip (a : R) := Density.rootInv (a*a)

theorem recip_mul {a : R} (ha : ∀ x, 0 < eval x a) : recip a * a = 1 := by
  apply eval_ext
  intro x
  have p : ∀ y, 0 < eval y (a*a) := fun y => by rw [map_mul]; exact mul_pos (ha y) (ha y)
  rw [map_mul,recip,Density.root_eval p,map_mul,← pow_two,Real.sqrt_sq (ha x).le,
    inv_mul_cancel₀ (ha x).ne',map_one]

theorem recip_jet {a : ℝ → R} (h : JetVariation a 0) (ha : ∀ x, 0 < eval x (a 0)) :
    JetVariation (fun t => recip (a t)) 0 := by
  have p : ∀ x, 0 < eval x (a 0 * a 0) := fun x => by
    rw [map_mul]; exact mul_pos (ha x) (ha x)
  have hp := (h.mul h).base.positive p
  have e := (h.mul h).invSqrt (G := fun t => recip (a t)) p
    (hp.mono (fun _ ht => Density.root_eval ht))
  simpa only [mul_zero,zero_mul,zero_add] using e

def volumeTail (h : Tensor R) (t : ℝ) : R :=
  (half R * recip ((g (lift h t)).v + 1)) * detTail h t

theorem volume_factor {h : Tensor R} (hh : PhysicalTT h) :
    ∀ᶠ t in 𝓝 (0:ℝ), (g (lift h t)).v = 1 + T t ^ 2 * volumeTail h t := by
  filter_upwards [det_factor hh] with t ht
  let v := (g (lift h t)).v
  have hv : ∀ x, 0 < eval x (v+1) := fun x => by
    rw [map_add,map_one]; exact add_pos (g_positive _ x) zero_lt_one
  rw [← g_square] at ht
  rw [volumeTail,mul_left_comm (T t ^ 2),← ht]
  change v = 1 + half R * recip (v+1) * (2 * (v*v-1))
  rw [show half R * recip (v+1) * (2 * (v*v-1)) =
    (2 * half R) * (recip (v+1) * (v+1)) * (v-1) by ring,half_spec,recip_mul hv]
  ring

theorem volumeTail_zero {h : Tensor R} (hh : PhysicalTT h) : volumeTail h 0 = 0 := by
  rw [volumeTail,detTail_zero hh,mul_zero]

theorem volumeTail_jet {h : Tensor R} (hh : PhysicalTT h) :
    JetVariation (volumeTail h) 0 := by
  have p : JetVariation (fun t => (g (lift h t)).v + 1) 0 := by
    simpa only [zero_add] using (v_jet hh).add (JetVariation.const 1)
  have e := (JetVariation.const (half R)).mul (recip_jet p (by
    intro x; rw [map_add,map_one]; exact add_pos (g_positive _ x) zero_lt_one))
  simpa only [zero_mul,mul_zero,zero_add] using e.mul (detTail_jet hh)

theorem volume_cubic {h : Tensor R} (hh : PhysicalTT h) (x : Point) :
    Tendsto (fun t : ℝ => (eval x (g (lift h t)).v - 1) / t^3)
      (𝓝[≠] 0) (𝓝 0) := by
  have d := (volumeTail_jet hh).base.pointwise x
  rw [map_zero] at d
  refine (hasDerivAt_iff_tendsto_slope.mp d).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (volume_factor hh),self_mem_nhdsWithin] with t he ht
  change t ≠ 0 at ht
  rw [slope_def_field,volumeTail_zero hh,map_zero,sub_zero,sub_zero,he,map_add,map_mul,
    map_one,map_pow,show eval x (T t) = t from (eval x).commutes _,add_sub_cancel_left]
  field_simp

#print axioms volume_factor
#print axioms volumeTail_jet
#print axioms volume_cubic
end ADM.Quantum.EinsteinKinetic
