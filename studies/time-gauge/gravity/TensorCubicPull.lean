import TensorCubicScale

/-! # The Einstein interaction distinguishes absolute coupling and time scales jointly -/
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

namespace Scale
variable {d u v : ℝ} {p : ℝ → ℂ}

namespace Map
variable (L : Map c d)

def pull (p : ℝ → ℂ) (r : ℝ) := p (L.atTime r) / L.a

theorem strict : StrictMono L.atTime := by
  intro x y h
  unfold atTime
  linarith [mul_lt_mul_of_pos_left h L.positive]

theorem smooth : ContDiff ℝ ∞ L.atTime := by unfold atTime; fun_prop

theorem pull_bump (hp : Bump (L.atTime s) (L.atTime t) p) : Bump s t (L.pull p) := by
  refine ⟨(hp.regular.comp L.smooth).div_const _,?_,?_⟩
  · filter_upwards [L.smooth.continuous.continuousAt (x:=s) |>.eventually hp.left] with x hx
    simp only [pull,hx,Pi.zero_apply,zero_div]
  · filter_upwards [L.smooth.continuous.continuousAt (x:=t) |>.eventually hp.right] with x hx
    simp only [pull,hx,Pi.zero_apply,zero_div]

theorem channels (k : ℝ) : (L.a:ℂ) * channel d k = channel c k := by
  unfold channel
  rw [← L.rate]
  push_cast
  ring

theorem prefactor (T : Triple) : (L.a:ℂ)^3 * multiplier d T = multiplier c T := by
  rw [multiplier,multiplier,← L.channels T.x,← L.channels T.y,← L.channels T.z]
  ring

theorem source (hc : c ≠ 0) (hd : d ≠ 0) (e : Catalog) (g : Triad) (r : ℝ) :
    (L.a:ℂ)^2 * sourceRate g e d (L.atTime r) = sourceRate g e c r := by
  rw [sourceRate_eq e g hd,sourceRate_eq e g hc,L.transport,Complex.ofReal_mul,
    ← L.prefactor (frequencies g),product,product,L.same_point]
  ring

theorem transfer (hc : c ≠ 0) (hd : d ≠ 0) (e : Catalog)
    (hp : Bump (L.atTime s) (L.atTime t) p) (g : Triad) :
    transition s t c (L.pull p) g = transition (L.atTime s) (L.atTime t) d p g := by
  rw [← integrated_source (L.pull_bump hp) hc g e,← integrated_source hp hd g e,
    atTime,atTime,← intervalIntegral.smul_integral_comp_mul_add,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [pull]
  rw [← L.source hc hd e g r,Complex.real_smul]
  have : (L.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.positive.ne'
  unfold atTime
  field_simp

#print axioms pull_bump
#print axioms source
#print axioms transfer

end Map

end Scale

end Readout

end Window

end ADM.Quantum.HJ.TensorCubic
