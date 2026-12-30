import EinsteinKineticDensity
import EinsteinKineticRicci

/-! Two-sided cubic Taylor limit for the fixed-time gravitational
Lagrangian on the closed torus. No choice of the second- or third-order
lapse and shift jets is prescribed. -/
noncomputable section
namespace ADM.Quantum.EinsteinKinetic
open EinsteinVertex TorusSpace Filter Finset
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

variable {h k : Tensor R} {n : ℝ → R} {n' : R} {X : ℝ → Vec R} {x : Vec R}

/-- Includes the cosmological term at Λ=3H², before multiplying by a³. -/
theorem kinetic_limit (H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) :
    Tendsto (fun t : ℝ =>
      (avg (density H h k n X t) - (-12*H^2) - t^2 * (avg (pair k k)/4)) / t^3)
      (𝓝[≠] 0) (𝓝 0) := by
  have d := (second_stationary H hh hk hn hx).derivative
  refine (hasDerivAt_iff_tendsto_slope.mp d).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (density_factor H hh hk hn X),
    self_mem_nhdsWithin] with t ht he
  change t ≠ 0 at he
  have v : avg (T (-12*H^2)) = -12*H^2 := by
    simpa only [mul_one,avg_one] using avg_T (-12*H^2) 1
  rw [slope_def_field,sub_zero,second_zero H hh hk n hx,ht,map_add,v,avg_T_sq,add_sub_cancel_left]
  field_simp

/-- The scalar curvature carries one power of a = exp(s). Both the
kinetic and cosmological terms carry a³. Coordinates have period 2π
and the action is averaged with unit comoving volume. -/
def lagrangian (s H : ℝ) (h k : Tensor R) (n : ℝ → R) (X : ℝ → Vec R) (t : ℝ) :=
  Real.exp s * spatial h n t + Real.exp (3*s) * avg (density H h k n X t)

def background (s H : ℝ) := Real.exp (3*s) * (-12*H^2)

def free (s : ℝ) (h k : Tensor R) :=
  Real.exp s * quadratic h + Real.exp (3*s) * (avg (pair k k)/4)

/-- Only the spatial vertex survives in the cubic coefficient. -/
theorem lagrangian_limit (s H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) :
    Tendsto (fun t : ℝ =>
      (lagrangian s H h k n X t - background s H - t^2 * free s h k) / t^3)
      (𝓝[≠] 0) (𝓝 (Real.exp s * cubic h)) := by
  have e := ((lapse_curvature hh hn).const_mul (Real.exp s)).add
    ((kinetic_limit H hh hk hn hx).const_mul (Real.exp (3*s)))
  rw [mul_zero,add_zero] at e
  refine e.congr fun t => ?_
  unfold lagrangian background free
  ring

theorem independent (s H : ℝ) (hh : PhysicalTT h) (hk : PhysicalTT k)
    (hn : JetVariation n n') (hx : VecJet X x) :
    Tendsto (fun t : ℝ =>
      (lagrangian s H h k n X t - lagrangian s H h k 0 0 t) / t^3)
      (𝓝[≠] 0) (𝓝 0) := by
  have a : JetVariation (0 : ℝ → R) 0 := JetVariation.const 0
  have b : VecJet (0 : ℝ → Vec R) 0 := fun _ => JetVariation.const 0
  have e := (lagrangian_limit s H hh hk hn hx).sub (lagrangian_limit s H hh hk a b)
  rw [sub_self] at e
  refine e.congr fun t => ?_
  ring

#print axioms kinetic_limit
#print axioms lagrangian_limit
#print axioms independent
end ADM.Quantum.EinsteinKinetic
