import SliceOrbitNoiseRms

/-! # An exact integral of the unequal-time commutator on one physical ensemble -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Kick
open Quantum MeasureTheory
open AntiWick.Infinite (End neutral vacuum vacuum_unit)
open Motion.Readout (meter detector hermitian contraction pointer speed speed_pos)
open Motion (Launch WaveBounds)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Osgood (expect)
variable {s c a T ε δ t r h p L : ℝ} {u : Atlas s c}
  {γ : ℝ → TorusAtlas.State} {j : Fin 5} {ρ : TorusQuantum.Width}

/-- One common ensemble for every experiment. The time on the launch segment
    is not the integration variable. -/
def rayState (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p r : ℝ) : ↥neutral :=
  pulse a ρ j h (r*p) vacuum

theorem ray_unit (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p r : ℝ) :
    ‖rayState a ρ j h p r‖ = 1 := (pulse_norm _ _ _ _ _ _).trans vacuum_unit

theorem ray_continuous (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) :
    Continuous (rayState a ρ j h p) := by
  have hv : Continuous (fun x => pulse a ρ j h x vacuum) :=
    continuous_iff_continuousAt.mpr fun x => (pulse_deriv a ρ j h x vacuum).continuousAt
  exact hv.comp (continuous_id.mul continuous_const)

def rayIm (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) (r : ℝ) :=
  (⟪rayState a ρ j h p r, B (rayState a ρ j h p r)⟫_ℂ).im

theorem rayIm_continuous (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) (B : End) :
    Continuous (rayIm a ρ j h p B) :=
  let hc := ray_continuous a ρ j h p
  Complex.continuous_im.comp (hc.inner (𝕜:=ℂ) (B.continuous.comp hc))

theorem ray_derivative (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (B : End) (r : ℝ) :
    let Y := meter a ρ j h
    HasDerivAt (fun u => expect B (rayState a ρ j h p u))
      (a*p/h * rayIm a ρ j h p (Y*B-B*Y) r) r := by
  have hd := pulse_deriv a ρ j h (r*p) vacuum
  have hq := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (r*p) hd
  have hf := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (r*p) (hd.inner ℂ hq)
  have hg := hf.comp r ((hasDerivAt_id' r).mul_const p)
  rw [one_mul] at hg
  let Y := meter a ρ j h
  let x := rayState a ρ j h p r
  change HasDerivAt (fun u => expect B (rayState a ρ j h p u))
    (response B x ((Complex.I*((a/h:ℝ):ℂ)) • Y x)*p) r at hg
  rw [response_phase B Y (hermitian _ _ _ _),
    show a/h * (⟪x,(Y*B-B*Y) x⟫_ℂ).im * p =
      a*p/h * (⟪x,(Y*B-B*Y) x⟫_ℂ).im by ring] at hg
  exact hg

theorem ray_identity (a : ℝ) (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ)
    (B : End) :
    let Y := meter a ρ j h
    contrast a ρ j h p B = a*p/h * ∫ r in (0:ℝ)..1, rayIm a ρ j h p (Y*B-B*Y) r := by
  let Y := meter a ρ j h
  have hd (r : ℝ) := ray_derivative a ρ j h p B r
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) (((continuous_const (y:=a*p/h)).mul
      (rayIm_continuous a ρ j h p (Y*B-B*Y))).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at hs
  simpa only [contrast,rayState,one_mul,zero_mul,pulse_zero,ContinuousLinearMap.one_apply]
    using hs.symm
#print axioms ray_unit
#print axioms ray_continuous
#print axioms rayIm_continuous
#print axioms ray_derivative
#print axioms ray_identity

end Kick

end ADM.Slice
