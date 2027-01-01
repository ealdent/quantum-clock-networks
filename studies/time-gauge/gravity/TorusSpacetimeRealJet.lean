import TorusSpacetimeGeometry

/-! # Existence of all real directional derivatives in the curvature tensor -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Spacetime
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

variable {s c : ℝ} {u : Atlas s c} {d : State} {b : Gauge u}
  {γ : ℝ → State} {τ : ℝ}
open TorusMetric Homogeneous


namespace Geometry

def directional (v : Tangent) (p : Point) (x : ℝ → Point → ℝ) :=
  HasDerivAt (fun t : ℝ => x (t*v.1) (p + t • v.2)) (along v p x) 0

theorem directional_of_regular {y : Field} (h : Regular (path b γ τ 0) y) (p : Point)
    (i : Axis) : directional (frame b (γ τ) p i) p (fun t x => eval x (y t)) := by
  rw [directional,along_eq h]
  rw [start] at h ⊢
  exact frame_derivative h p i

theorem directional_frame (h : ADMAt b γ τ) (p : Point) (i j k : Axis) :
    directional (frame b (γ τ) p i) p (fun t x => entry (frame b (γ (τ+t)) x j) k) := by
  simp only [component_eq]
  exact directional_of_regular (component_regular h j k) p i

theorem directional_metric (h : ADMAt b γ τ) (p : Point) (i j k : Axis) :
    directional (frame b (γ τ) p i) p (fun t x => metric b γ (τ+t) x j k) := by
  simp only [metric,metric_components]
  exact directional_of_regular (metric_regular h j k) p i

theorem directional_connection (h : ∀ᶠ t in 𝓝 τ, ADMAt b γ t) (p : Point) (i k j l : Axis) :
    directional (frame b (γ τ) p i) p (fun t x => connection b γ (τ+t) x k j l) := by
  have hd := directional_of_regular (coefficients_regular h k j l) p i
  rw [directional,along_eq (coefficients_regular h k j l)] at hd
  rw [directional,connection_derivative h p i j k l]
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => τ+t*(frame b (γ τ) p i).1) (𝓝 0) (𝓝 τ) := by
    simpa only [zero_mul,add_zero] using
      (show ContinuousAt (fun t : ℝ => τ+t*(frame b (γ τ) p i).1) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually h] with t hr
  exact connection_eq hr _ k j l

end Geometry

#print axioms Geometry.directional_frame
#print axioms Geometry.directional_metric
#print axioms Geometry.directional_connection

end ADM.Quantum.TorusAtlas.Spacetime
