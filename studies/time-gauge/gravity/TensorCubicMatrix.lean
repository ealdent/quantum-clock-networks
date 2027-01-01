import TensorCubicSignBound

/-! # Integrated Einstein weights and Hermitian conjugation on the physical sector -/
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

open Wick
open scoped ComplexConjugate

def moment (s t c : ℝ) (f : ℝ → ℂ) (g : Triad) (j : Signs) : ℂ :=
  ∫ r in s..t, Window.raise c f r * instant c r g j

def matrix (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) : Coeffs e :=
  fun g => moment s t c f g.val

theorem hermitian (e : Catalog) (s t c : ℝ) (f : ℝ → ℂ) (hr : ∀ r, conj (f r) = f r) :
    Hermitian e (matrix e s t c f) := by
  intro g j
  simp only [matrix,moment,instant_flip,Window.raise,intervalIntegral,map_sub,
    ← integral_conj]
  simp only [map_mul,hr,Complex.conj_ofReal,mul_neg,MeasureTheory.integral_neg]
  ring

theorem instant_wave (hc : c ≠ 0) (g : Triad) (j : Signs) (r : ℝ) :
    instant c r g j = V g * signedM c g j *
      tripleWave c (mark j.1 (siteK g.a)) (mark j.2.1 (siteK g.b)) (mark j.2.2 (siteK g.d)) r := by
  simp only [instant,sign_amp hc (siteK_pos _),signedM,tripleWave]
  ring

theorem Bump.moment_eq (h : Bump s t f) (hc : c ≠ 0) (g : Triad) (j : Signs) :
    let x := mark j.1 (siteK g.a)
    let y := mark j.2.1 (siteK g.b)
    let z := mark j.2.2 (siteK g.d)
    moment s t c f g j = V g * signedM c g j * mix s t c f (x+y+z) (x*y+y*z+z*x) (x*y*z) := by
  dsimp only
  rw [moment,← h.mixed hc,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [instant_wave hc,mul_left_comm]

theorem Bump.pure (h : Bump s t f) (hc : c ≠ 0) (g : Triad) :
    Complex.I * moment s t c f g (true,true,true) = transition s t c f g := by
  rw [h.moment_eq hc,transition]
  change Complex.I * ((V g:ℂ) * multiplier c (frequencies g) *
    contribution s t c f (frequencies g)) = _
  ring

#print axioms hermitian
#print axioms Bump.moment_eq
#print axioms Bump.pure

end Window

end ADM.Quantum.HJ.TensorCubic
