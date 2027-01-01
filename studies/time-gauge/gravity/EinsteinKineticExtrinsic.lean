import EinsteinKineticShift
import EinsteinKineticLapse

/-! Kinetic invariant of the mixed extrinsic curvature, including the
Lie derivative of a second-order shift. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

def excess (h k : Tensor R) (X : ℝ → Vec R) (t : ℝ) :=
  correction h k t - drag h X t
def tangent (h k : Tensor R) (X : ℝ → Vec R) (t : ℝ) :=
  k + T t • excess h k X t
def expansion (h k : Tensor R) (X : ℝ → Vec R) (t : ℝ) := diag (excess h k X t)

def kinetic (A : Tensor R) : R := diag (act A A) - diag A ^ 2

@[simp] theorem tangent_zero (h k : Tensor R) (X : ℝ → Vec R) :
    tangent h k X 0 = k := by rw [tangent,T_zero,zero_smul,add_zero]

variable {h k : Tensor R} {X : ℝ → Vec R} {x : Vec R}

theorem trace_tangent (h : Tensor R) (hk : PhysicalTT k) (X : ℝ → Vec R) (t : ℝ) :
    diag (tangent h k X t) = T t * expansion h k X t := by
  rw [tangent,trace_add,trace_mul,zero_trace hk,zero_add,expansion]

theorem expansion_mean (hh : PhysicalTT h) (k : Tensor R) (hx : VecJet X x) :
    avg (expansion h k X 0) = 0 ∧ Stationary (expansion h k X) := by
  obtain ⟨r,hr⟩ := drag_jet hh hx
  obtain ⟨a,b⟩ := mean_drag hh hr
  constructor
  · rw [expansion,excess,trace_sub,trace_correction,map_sub,map_zero,a,sub_zero]
  · exact ⟨_,((correction_jet hh k).sub hr).trace,
      by rw [trace_sub,trace_next,map_sub,map_zero,b,sub_zero]⟩

theorem tangent_jet (hh : PhysicalTT h) (k : Tensor R) (hx : VecJet X x) :
    MatJet (tangent h k X) (excess h k X 0) := by
  obtain ⟨r,hr⟩ := drag_jet hh hx
  simpa only [zero_add] using (MatJet.const k).add ((correction_jet hh k).sub hr).time

theorem kinetic_stationary (hh : PhysicalTT h) (hk : PhysicalTT k) (hx : VecJet X x) :
    Stationary (fun t => kinetic (tangent h k X t)) := by
  have u := tangent_jet hh k hx
  have e := (u.mul u).trace.sub (u.trace.mul u.trace)
  simp only [tangent_zero,zero_trace hk,mul_zero,zero_mul,zero_add,sub_zero,
    trace_add,trace_cycle (excess h k X 0) k] at e
  refine ⟨diag (act k (excess h k X 0)) + diag (act k (excess h k X 0)),?_,?_⟩
  · simpa only [kinetic,pow_two] using e
  · rw [excess,drag_zero,act_sub,trace_sub,map_add,map_sub,trace_orthogonal,
      spatial_orthogonal hk,map_zero]
    ring

/-- Mixed-index E before division by the lapse. H is the logarithmic
rate of the length scale. -/
def E (H : ℝ) (h k : Tensor R) (X : ℝ → Vec R) (t : ℝ) : Tensor R :=
  T H • delta + half R • act (g (lift h t)).b
    (velocity h k t - lie chart (T t ^ 2 • X t) (g (lift h t)).q)

theorem E_factor (H : ℝ) (hh : PhysicalTT h) (k : Tensor R) (X : ℝ → Vec R) :
    ∀ᶠ t in 𝓝 (0:ℝ), E H h k X t =
      T H • delta + (half R * T t) • tangent h k X t := by
  filter_upwards [upper_factor hh k] with t ht
  rw [E,act_sub,ht,lie_T,act_scale,tangent,excess,drag]
  simp only [pow_two,mul_smul,smul_add,smul_sub]
  abel

theorem kinetic_background (H t y : R) (A : Tensor R) (ha : diag A = t*y) :
    kinetic (H • delta + (half R*t) • A) =
      -6 * H^2 - 2*H*t^2*y + half R^2 * t^2 * kinetic A := by
  rw [kinetic,kinetic]
  simp only [add_act,act_add,scale_act,act_scale,delta_act,act_delta,trace_add,trace_mul,
    trace_delta,ha]
  calc
    _ = -6*H^2 - 2*H*t^2*y*(2*half R) + half R^2*t^2*(diag (act A A) - (t*y)^2) := by ring
    _ = _ := by rw [half_spec, mul_one]

theorem E_kinetic (H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k) (X : ℝ → Vec R) :
    ∀ᶠ t in 𝓝 (0:ℝ), kinetic (E H h k X t) =
      -6 * T H^2 - 2*T H*T t^2*expansion h k X t +
        half R^2 * T t^2 * kinetic (tangent h k X t) := by
  filter_upwards [E_factor H hh k X] with t ht
  rw [ht,kinetic_background _ _ _ _ (trace_tangent h hk X t)]

#print axioms expansion_mean
#print axioms kinetic_stationary
#print axioms E_factor
#print axioms E_kinetic
end ADM.Quantum.EinsteinKinetic
