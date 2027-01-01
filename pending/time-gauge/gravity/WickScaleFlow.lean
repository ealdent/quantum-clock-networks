import WickScaleFrame
import WickScaleMoments

/-!
At any coupling the selected groups of two scaled Wick matrices agree
after a change of preparation frame and a rescaling of the coupling.
In a common frame this is an equality of unitaries on all physical vectors.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
open ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open Flow Flow.DeSitter Flow.DeSitter.Torus
open Filter Set Wick
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
variable {c d s t u v : ℝ} {f p : ℝ → ℂ}
variable (e : Catalog) {a b : ℝ}

theorem flow_scale (H : Drive s t c f) (K : Drive a b d p) {r : ℝ} (hr : r ≠ 0)
    (hm : ∀ g j, matrix e s t c f g j = (r:ℂ) * matrix e a b d p g j)
    (u v α : ℝ) (x : fixed e) :
    H.flow e u α (reframe e d v c u x) = reframe e d v c u (K.flow e v (r*α) x) := by
  have hj := closed_scale (d:=d) (v:=v) (c:=c) (u:=u)
    (K.decay_matrix K.ne e) (H.decay_matrix H.ne e) hr (K.symmetry e) (H.symmetry e) hm
  rw [Drive.flow, Drive.flow, hj.evolve (K.extend e v) (H.extend e u), mul_neg]

theorem preparation_scale (H : Drive s t c f) (K : Drive a b d p) {r : ℝ} (hr : r ≠ 0)
    (hm : ∀ g j, matrix e s t c f g j = (r:ℂ) * matrix e a b d p g j)
    (u v α : ℝ) :
    H.preparation e u α = reframe e d v c u (K.preparation e v (r*α)) := by
  rw [Drive.preparation, Drive.preparation, ← flow_scale e H K hr hm, reframe_state]

theorem observe_scale (H : Drive s t c f) (K : Drive a b d p) {r : ℝ} (hr : r ≠ 0)
    (hm : ∀ g j, matrix e s t c f g j = (r:ℂ) * matrix e a b d p g j)
    (g : Triad) (α : ℝ) :
    observe e (H.preparation e t) g α = observe e (K.preparation e b) g (r*α) := by
  rw [(H.trials e).observe_eq H.ne, (K.trials e).observe_eq K.ne,
    preparation_scale e H K hr hm t b, ← reframe_state (d:=d) (v:=b) (c:=c) (u:=t) e,
    ← reframe_excited (d:=d) (v:=b) (c:=c) (u:=t) e g,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]

namespace Map
variable (L : Map c d)

theorem flow_common (H : Drive s t c f) (K : Drive (L.atTime s) (L.atTime t) d p)
    {r : ℝ} (hr : r ≠ 0)
    (hm : ∀ g j, matrix e s t c f g j = (r:ℂ) * matrix e (L.atTime s) (L.atTime t) d p g j)
    (u α : ℝ) : H.flow e u α = K.flow e (L.atTime u) (r*α) := by
  have he (x : fixed e) : reframe e d (L.atTime u) c u x = x := by
    rw [reframe, L.same_frame e H.ne K.ne, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  apply LinearIsometryEquiv.ext
  intro x
  simpa only [he] using flow_scale e H K hr hm u (L.atTime u) α x

theorem flow_compose (H : Drive s t c (fun r => p (L.atTime r)))
    (K : Drive (L.atTime s) (L.atTime t) d p) (u α : ℝ) :
    H.flow e u α = K.flow e (L.atTime u) (L.a*α) :=
  L.flow_common e H K L.positive.ne' (fun g j => L.moment_scale H.ne K.ne g.val j) u α

theorem flow_pull (H : Drive s t c (L.pull p)) (K : Drive (L.atTime s) (L.atTime t) d p)
    (u α : ℝ) : H.flow e u α = K.flow e (L.atTime u) α := by
  have hm (g : Ordered e) (j : Signs) : matrix e s t c (L.pull p) g j =
      ((1:ℝ):ℂ) * matrix e (L.atTime s) (L.atTime t) d p g j := by
    rw [Complex.ofReal_one, one_mul]
    exact L.moment_pull H.ne K.ne g.val j
  simpa only [one_mul] using L.flow_common e H K one_ne_zero hm u α

/-- Amplitude compensation preserves the entire prepared ray, including
its phase, for every real coupling. -/
theorem preparation_pull (H : Drive s t c (L.pull p))
    (K : Drive (L.atTime s) (L.atTime t) d p) (u : ℝ) :
    H.preparation e u = K.preparation e (L.atTime u) := by
  funext α
  rw [Drive.preparation, Drive.preparation, L.flow_pull e H K, Torus.state, Torus.state,
    L.same_frame e H.ne K.ne]

/-- Such a compensated drive is always admissible when both rates are nonzero. -/
theorem admit_pull (hc : c ≠ 0) (K : Drive (L.atTime s) (L.atTime t) d p) :
    Drive s t c (L.pull p) := by
  refine ⟨L.pull_bump K.toBump, hc, fun r => ?_⟩
  rw [pull, map_div₀, K.real, Complex.conj_ofReal]

end Map

#print axioms flow_scale
#print axioms observe_scale
#print axioms Map.flow_compose
#print axioms Map.preparation_pull
end ADM.Quantum.HJ.TensorCubic.Window.Readout.Scale
