import TensorCubicFinite

/-! # Strong cutoff convergence of the Einstein vacuum response with a smooth time profile -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

def pulse (e : Catalog) (s t c u : ℝ) (f : ℝ → ℂ) :=
  Burst.synth e c u (data e s t c f)

variable (e : Catalog) (u : ℝ)

/-- Take the time integral before removing the spatial cutoff. -/
theorem Bump.limit (h : Bump s t f) (hc : c ≠ 0) :
    Tendsto (finite e s t c u f) atTop (𝓝 (pulse e s t c u f)) := by
  rw [show finite e s t c u f = _ from funext (finite_sum e u h hc)]
  exact (Burst.hasSum e c u _ (h.summable hc e)).comp (Collinear.cutoff_tendsto e)

theorem Bump.norm_sq (h : Bump s t f) (hc : c ≠ 0) :
    ‖pulse e s t c u f‖^2 = 2 * ∑' g, ‖data e s t c f g‖^2 :=
  Burst.norm_sq e c u _ (h.summable hc e)

theorem Bump.evolves (h : Bump s t f) (hc : c ≠ 0) (v : ℝ) :
    evolution e c u v (pulse e s t c u f) = pulse e s t c v f :=
  Burst.evolves e c u v _ (h.summable hc e)

theorem orient_rate (g : Triad) (c r : ℝ) :
    sourceRate (Burst.orient e g).val e c r = sourceRate g e c r := by
  rw [Burst.orient]
  split
  · rfl
  · rw [scalar_rate,scalar_rate]
    simp only [V,Burst.swap,vertex,Triad.amplitude₃,Triad.amplitude]
    push_cast
    ring

theorem orient_state (g : Triad) (c : ℝ) :
    (Burst.orient e g).val.excited e c u = g.excited e c u := by
  rw [Burst.orient]
  split
  · rfl
  · have hp : (Burst.swap g).pattern e = g.pattern e := by
      apply Finsupp.ext
      intro n
      simp [Triad.pattern_at,Triad.active,Burst.swap,Triad.i,Triad.j,Triad.l,
        or_left_comm]
    apply Subtype.ext
    rw [Triad.excited_val,Triad.excited_val]
    exact congrArg (fun w => prepare e c u (Occupation.vector w)) hp

/-- This includes either ordering of the two positive sites. -/
theorem Bump.read (h : Bump s t f) (hc : c ≠ 0) (g : Triad) :
    ⟪g.excited e c u,pulse e s t c u f⟫_ℂ = ∫ r in s..t, f r * sourceRate g e c r := by
  rw [← orient_state e u g c,pulse,Burst.coefficient e c u _ (h.summable hc e),data,
    ← integrated_source h hc _ e]
  simp_rw [orient_rate]

theorem Bump.read_transition (h : Bump s t f) (hc : c ≠ 0) (g : Triad) :
    ⟪g.excited e c u,pulse e s t c u f⟫_ℂ = transition s t c f g := by
  rw [Bump.read e u h hc,integrated_source h hc]

#print axioms Bump.limit
#print axioms Bump.norm_sq
#print axioms Bump.evolves
#print axioms Bump.read_transition

end Window

end ADM.Quantum.HJ.TensorCubic
