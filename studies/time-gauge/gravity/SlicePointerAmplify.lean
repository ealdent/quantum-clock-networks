import SlicePointerPulse
import SlicePointerResponse

/-! # A finite on/off pulse implementation of the integrated commutator -/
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
section Single
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable {A : Op E} (ha : IsSelfAdjoint A) (hn : ‖A‖ ≤ 1)
include ha hn in
theorem single (x : E) :
    plus (LinearIsometryEquiv.refl ℂ E) (forward ha hn) x -
      minus (LinearIsometryEquiv.refl ℂ E) (forward ha hn) x = expect A x := by
  rw [difference]
  change (⟪x,unit A x⟫_ℂ).re = _
  have hi : (⟪x,disc A x⟫_ℂ).im = 0 := by
    have hs : ⟪disc A x,x⟫_ℂ = ⟪x,disc A x⟫_ℂ := (disc_self A).isSymmetric x x
    have he := congrArg Complex.im ((inner_conj_symm (disc A x) x).trans hs)
    rw [Complex.conj_im] at he
    linarith
  rw [unit,add_apply,smul_apply,inner_add_right,inner_smul_right,Complex.add_re,
    Complex.I_mul_re,hi,neg_zero,add_zero]
  rfl

end Single

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h r t p : ℝ)

/-- Uniform classical randomization of the pulse parameter within the segment. -/
def direct : ℝ := ∫ q in (0:ℝ)..1, port β ρ w h r t (input a ρ p h q)

theorem direct_law :
    direct β ρ w h r t p ∈ Icc (0:ℝ) 1 ∧
      2 * direct β ρ w h r t p - 1 = mixed β ρ w h r t p := by
  let F := fun q => port β ρ w h r t (input a ρ p h q)
  have hp (q : ℝ) := port_law β ρ w h r t (unit_input a ρ p h q)
  have he (q : ℝ) : signal β ρ w h r t (input a ρ p h q) = 2 * F q - 1 := (hp q).2
  have hf : Continuous F := by
    rw [show F = fun q => (signal β ρ w h r t (input a ρ p h q) + 1) / 2 by
      funext q; rw [he]; ring]
    exact (((signal_continuous β ρ w h r t).comp
      (input_continuous a ρ p h)).add continuous_const).div_const _
  have hi : IntervalIntegrable F MeasureTheory.volume 0 1 := hf.intervalIntegrable _ _
  have hc := intervalIntegrable_const (μ:=MeasureTheory.volume) (a:=(0:ℝ)) (b:=1) (c:=(1:ℝ))
  refine ⟨⟨intervalIntegral.integral_nonneg zero_le_one (fun q _ => (hp q).1.1),?_⟩,?_⟩
  · have hh := intervalIntegral.integral_mono_on zero_le_one hi hc (fun q _ => (hp q).1.2)
    simpa using hh
  · rw [mixed]
    simp_rw [he]
    rw [intervalIntegral.integral_sub (hi.const_mul _) hc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const]
    simp
    rfl

/-- First-port frequency of a single-setting real quadrature. -/
def read (x : ↥neutral) :=
  plus (LinearIsometryEquiv.refl ℂ ↥neutral)
    (forward (Motion.Readout.hermitian a ρ 2 h) (Motion.Readout.contraction a ρ 2 h))
    ((path β ρ w h).U h⁻¹ r t x)

theorem read_law {x : ↥neutral} (hx : ‖x‖ = 1) :
    read β ρ w h r t x ∈ Icc (0:ℝ) 1 ∧ 2 * read β ρ w h r t x - 1 =
      expect (atSlice (path β ρ w h) h r t (meter a ρ 2 h)) x := by
  let U := forward (Motion.Readout.hermitian a ρ 2 h) (Motion.Readout.contraction a ρ 2 h)
  let v := (path β ρ w h).U h⁻¹ r t x
  let I := LinearIsometryEquiv.refl ℂ ↥neutral
  have he : plus I U v + minus I U v = 1 := by
    rw [total,show ‖v‖ = 1 by unfold v; rw [Path.U_norm,hx],one_pow]
  change plus I U v ∈ _ ∧ 2 * plus I U v - 1 = _
  refine ⟨⟨sq_nonneg _,?_⟩,?_⟩
  · have h0 : 0 ≤ minus I U v := sq_nonneg _
    linarith only [he,h0]
  · rw [Restart.expect_atSlice,← single (Motion.Readout.hermitian a ρ 2 h)
      (Motion.Readout.contraction a ρ 2 h)]
    change _ = plus I U v - minus I U v
    linarith only [he]

/-- Toss a fair bit. On the pulse branch keep the measured bit,
on the no-pulse branch invert it. All trials are counted. -/
def boosted : ℝ :=
  (read β ρ w h r t (pulse a ρ 2 h p vacuum) + (1 - read β ρ w h r t vacuum)) / 2

theorem boosted_law :
    boosted β ρ w h r t p ∈ Icc (0:ℝ) 1 ∧
      2 * (2 * boosted β ρ w h r t p - 1) = Restart.response β ρ w 2 p h r t := by
  have h0 := read_law β ρ w h r t vacuum_unit
  have h1 := read_law β ρ w h r t (x:=pulse a ρ 2 h p vacuum)
    (by rw [Kick.pulse_norm,vacuum_unit])
  rw [boosted,Restart.response,Kick.contrast,← h0.2,← h1.2]
  refine ⟨⟨?_,?_⟩,by ring⟩ <;> linarith only [h0.1.1,h0.1.2,h1.1.1,h1.1.2]

/-- Exact amplification of the direct commutator signal, with no perturbative error. -/
theorem amplification :
    2 * boosted β ρ w h r t p - 1 = a*p/h * (2 * direct β ρ w h r t p - 1) := by
  rw [(direct_law β ρ w h r t p).2]
  linarith only [(boosted_law β ρ w h r t p).2,mixed_eq β ρ w h r t p]

#print axioms single
#print axioms direct_law
#print axioms read_law
#print axioms boosted_law
#print axioms amplification
end ADM.Slice.Pointer
