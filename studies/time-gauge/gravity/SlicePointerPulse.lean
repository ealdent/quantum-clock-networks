import SlicePointerMetric

/-! # A common input ensemble, specified by a unitary pulse on the physical vacuum -/
noncomputable section
namespace ADM.Slice.Pointer
open Pair ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate InnerProduct Real
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1400000


open Quantum Filter Set
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Motion (Launch WaveBounds)
open Motion.Readout (meter speed speed_pos)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open Sharp.Free (path)
open TorusUnitary (Path)
open NeutralPoint (gain gain_pos)
open LocalForm (metric metric_self)
open Restart (atSlice Near)
variable {s c a p ε T h r t : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
attribute [local instance] Quantum.TorusUnitary.Path.realE

open Osgood (expect)
open Kick (pulse)
variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h r t p : ℝ)

def input (a : ℝ) (ρ : TorusQuantum.Width) (p h q₀ : ℝ) : ↥neutral :=
  pulse a ρ 2 h (q₀ * p) vacuum

@[simp] theorem unit_input (a : ℝ) (ρ : TorusQuantum.Width) (p h q₀ : ℝ) :
    ‖input a ρ p h q₀‖ = 1 := by rw [input,Kick.pulse_norm,vacuum_unit]

theorem input_continuous (a : ℝ) (ρ : TorusQuantum.Width) (p h : ℝ) :
    Continuous (input a ρ p h) := by
  have hc : Continuous (fun s => pulse a ρ 2 h s vacuum) :=
    continuous_iff_continuousAt.mpr fun s => (Kick.pulse_deriv a ρ 2 h s vacuum).continuousAt
  exact hc.comp (continuous_id.mul continuous_const)

theorem slice_self : IsSelfAdjoint (atSlice (path β ρ w h) h r t (meter a ρ 2 h)) := by
  change star _ = _
  rw [atSlice,star_mul,star_mul,Path.U_star,Path.U_star,(Motion.Readout.hermitian a ρ 2 h).star_eq,
    mul_assoc]

theorem pulse_response (x : ↥neutral) :
    let Z := atSlice (path β ρ w h) h r t (meter a ρ 2 h)
    Kick.response Z x ((Complex.I * (↑(a/h):ℂ)) • meter a ρ 2 h x) =
      2 * (a/h) * signal β ρ w h r t x := by
  dsimp only
  rw [Kick.response_phase _ _ (Motion.Readout.hermitian a ρ 2 h),
    commutator (Motion.Readout.hermitian a ρ 2 h) (slice_self β ρ w h r t), signal_at]
  simp
  ring

theorem along (q₀ : ℝ) :
    let Z := atSlice (path β ρ w h) h r t (meter a ρ 2 h)
    HasDerivAt (fun q => expect Z (input a ρ p h q))
      (2 * (a*p/h) * signal β ρ w h r t (input a ρ p h q₀)) q₀ := by
  let Z := atSlice (path β ρ w h) h r t (meter a ρ 2 h)
  have hd := Kick.pulse_deriv a ρ 2 h (q₀*p) vacuum
  have hq := (Z.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (q₀*p) hd
  have hf := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (q₀*p) (hd.inner ℂ hq)
  have hg := hf.comp q₀ ((hasDerivAt_id' q₀).mul_const p)
  rw [one_mul] at hg
  change HasDerivAt (fun q => expect Z (input a ρ p h q))
    (Kick.response Z (input a ρ p h q₀)
      ((Complex.I * (↑(a/h):ℂ)) • meter a ρ 2 h (input a ρ p h q₀)) * p) q₀ at hg
  rw [show Kick.response Z _ _ = _ from pulse_response β ρ w h r t (input a ρ p h q₀)] at hg
  convert hg using 1
  ring

theorem signal_continuous : Continuous (fun x => signal β ρ w h r t x) := by
  simp_rw [signal_at]
  fun_prop

def mixed : ℝ := ∫ q in (0:ℝ)..1, signal β ρ w h r t (input a ρ p h q)

theorem mixed_eq :
    2 * (a*p/h) * mixed β ρ w h r t p = Restart.response β ρ w 2 p h r t := by
  let Z := atSlice (path β ρ w h) h r t (meter a ρ 2 h)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun q => expect Z (input a ρ p h q))
    (f' := fun q => 2 * (a*p/h) * signal β ρ w h r t (input a ρ p h q))
    (a:=0) (b:=1) (fun q _ => along β ρ w h r t p q)
    ((continuous_const.mul ((signal_continuous β ρ w h r t).comp
      (input_continuous a ρ p h))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [input,one_mul,zero_mul,Kick.pulse_zero,one_apply] using hi

#print axioms unit_input
#print axioms along
#print axioms mixed_eq
end ADM.Slice.Pointer
