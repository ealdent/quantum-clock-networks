import SliceContinuousEinsteinDirection
import SliceContinuousActsExact

/-! # One tilted physical test separates an interval of vacuum shapes -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.EinsteinBand
open Filter Set Quantum
open scoped Topology ContDiff Matrix
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusModuli (Hom)
open Quantum.Osgood (staticState)
open Quantum.Osgood.Static (history)
open Quantum.TorusAtlas.Homogeneous (RegularAt path_regular)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1600000

variable {s c a r t : ℝ} {u : Atlas s c} {e : Hom}

open Cone

/-- The spatial coordinate reads the same tangent component on every one
of the tilted test surfaces, since the shared normal has zero shift. -/
def probe : V →L[ℝ] ℝ := direction.comp (ContinuousLinearMap.snd ℝ ℝ X)

theorem probe_tilt (c t : ℝ) (x : X) :
    probe ((slant base (axis c) direction t).2 x) = direction x := by
  rw [slant_apply,base_space]
  simp [probe,axis]

theorem small_tilts (w : Window u a) (b : Gauge u) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ r : Tilt (Label a),
      r.Realizes (frames w b) base (axis c) direction ∧ Function.Injective r.m ∧
      r.t = t ∧ r.a = 1/2 := by
  filter_upwards [tilts (frames w b) (common w b) (normal w b)
    (joint_open w b) direction (direction_continuous w b)] with t ht
  obtain ⟨r,hr,hrt,hra⟩ := ht
  refine ⟨r,hr,?_,hrt,hra⟩
  intro ξ η he
  rw [hr.initial ξ,hr.initial η] at he
  exact direction_injective w b he

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D : Readout (Label a) E} {h : ℝ} {B : Surface → Pair.Op E}
  {𝒟 : Submodule ℂ (Surface → E)} {K L R : Module.End ℂ ↥𝒟}

/-- No choice of Hilbert fiber, readout, correction or generators enters
the choice of the tilted physical probe. -/
theorem separating (w : Window u a) (b : Gauge u)
    (α : Acts (frames w b) D direction h B 𝒟 K L R) (hh : h ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∀ v, α.test (slant base (axis c) direction t) probe v = 0) ↔ D.sharp = ⊤ := by
  filter_upwards [small_tilts w b] with t ht
  obtain ⟨r,hr,hi,rfl,_⟩ := ht
  exact α.separating (family w b) hr (probe_tilt c r.t) hh ⟨0,le_rfl,(half_pos w.pos).le⟩ hi

#print axioms small_tilts
#print axioms separating
end ADM.Slice.ContinuousMeter.EinsteinBand
