import TensorCubicDirection
import TensorCubicIdentifies

/-! # Four binary probabilities measure the first-order response without knowing the time -/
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

namespace Readout
open Binary
open scoped ComplexConjugate

variable (e : Catalog)

/-- A data condition on an actual preparation family. It makes no
assumption about its second derivative or the untested components. -/
structure Trials (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) (Y : ℝ → fixed e) : Prop where
  unit : ∀ a, ‖Y a‖ = 1
  start : Y 0 = Torus.state e c t
  base : Tendsto (fun a => ⟪Torus.state e c t,Y a⟫_ℂ) (𝓝 (0:ℝ)) (𝓝 1)
  first : ∀ g : Triad, Tendsto (fun a => ⟪g.excited e c t,Y a⟫_ℂ / (a:ℂ))
    (𝓝[≠] (0:ℝ)) (𝓝 (transition s t c f g))

def model (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) :=
  ray (Torus.state e c t) (pulse e s t c t f)

theorem model_trials (h : Bump s t f) (hc : c ≠ 0) : Trials e s t c f (model e s t c f) := by
  have u := Torus.unit e c t
  have hp := pulse_perp e t h hc
  refine ⟨ray_unit u hp,ray_start u _,ray_base u hp,fun g => ?_⟩
  rw [← Bump.read_transition e t h hc]
  exact ray_first u _ _ (excited_perp e t c g)

def observe (e : Catalog) (Y : ℝ → fixed e) (g : Triad) (a : ℝ) :=
  let d := -4 * probeRate e (Y 0) 0
  coherence (Torus.state e d 0) (g.excited e d 0) (Y a)

def record (e : Catalog) (Y : ℝ → fixed e) (g : Triad) : ℂ :=
  deriv (observe e Y g) 0

variable {e} {Y : ℝ → fixed e}

theorem Trials.observe_eq (h : Trials e s t c f Y) (hc : c ≠ 0) (g : Triad) (a : ℝ) :
    observe e Y g a = conj ⟪Torus.state e c t,Y a⟫_ℂ * ⟪g.excited e c t,Y a⟫_ℂ := by
  unfold observe
  rw [h.start,Torus.signed_rate]
  have e1 : Torus.state e (-4*DeSitter.rate c t) 0 = Torus.state e c t := by
    rw [Torus.state,at_rate e t hc]; rfl
  have e2 : g.excited e (-4*DeSitter.rate c t) 0 = g.excited e c t := by
    rw [Triad.excited,at_rate e t hc]; rfl
  simp only [e1,e2]
  exact coherence_eq _ _ (Torus.unit _ _ _) (g.unit _ _ _) (excited_perp e t c g) _

theorem Trials.slope (h : Trials e s t c f Y) (hc : c ≠ 0) (g : Triad) :
    HasDerivAt (observe e Y g) (transition s t c f g) 0 := by
  have h0 : observe e Y g 0 = 0 := by
    rw [h.observe_eq hc,h.start,← inner_conj_symm (g.excited e c t) (Torus.state e c t),
      excited_perp,map_zero,mul_zero]
  have l := (h.base.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).star.mul (h.first g)
  rw [star_one,one_mul] at l
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine l.congr' (Eventually.of_forall fun a => ?_)
  rw [slope_def_module,h0,sub_zero,sub_zero,h.observe_eq hc]
  simp only [Complex.star_def,Complex.real_smul,Complex.ofReal_inv]
  ring

theorem Trials.read (h : Trials e s t c f Y) (hc : c ≠ 0) (g : Triad) :
    record e Y g = transition s t c f g := (h.slope hc g).deriv

#print axioms model_trials
#print axioms Trials.slope
#print axioms Trials.read

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
