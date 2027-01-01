import TensorCubicParts

/-! # Windowed expansion of the three-position source in four Fourier integrals -/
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

def stencil (c : ℝ) (j : ℕ) (f : ℝ → ℂ) (r : ℝ) := raise c f r * (path c r)^j

theorem path_smooth (hc : c ≠ 0) : ContDiff ℝ ∞ (path c) := by
  have u : ContDiff ℝ ∞ (fun r => hubble c * size c r) := by unfold size; fun_prop
  have d := u.inv (fun r => mul_ne_zero (Complex.ofReal_ne_zero.mp (rate_ne hc))
    (size_pos c r).ne')
  unfold path point
  simp only [div_eq_mul_inv,← Complex.ofReal_mul,← Complex.ofReal_inv]
  exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp d)

theorem Bump.stencil (h : Bump s t f) (hc : c ≠ 0) (j : ℕ) :
    Bump s t (Window.stencil c j f) :=
  (h.raise c).mul ((path_smooth hc).pow j)

def Fourier (s t c : ℝ) (f : ℝ → ℂ) (S : ℝ) (j : ℕ) :=
  test s t c S (stencil c j f)

def contribution (s t c : ℝ) (f : ℝ → ℂ) (T : Triple) :=
  Fourier s t c f T.sum 0 + T.sum * Fourier s t c f T.sum 1 +
    T.pairs * Fourier s t c f T.sum 2 + T.prod * Fourier s t c f T.sum 3

theorem product_eq (T : Triple) (hc : c ≠ 0) (r : ℝ) :
    product T c r = (1 + T.sum * path c r + T.pairs * (path c r)^2 +
      T.prod * (path c r)^3) * oscillation c T.sum r := by
  rw [product,combined,polynomial,oscillation,conformal hc]

theorem smear_eq (T : Triple) (hc : c ≠ 0) (f : ℝ → ℂ) (r : ℝ) :
    raise c f r * product T c r =
      stencil c 0 f r * oscillation c T.sum r +
      (T.sum:ℂ) * (stencil c 1 f r * oscillation c T.sum r) +
      (T.pairs:ℂ) * (stencil c 2 f r * oscillation c T.sum r) +
      (T.prod:ℂ) * (stencil c 3 f r * oscillation c T.sum r) := by
  rw [product_eq T hc]
  unfold stencil
  ring

#print axioms path_smooth
#print axioms smear_eq

end Window

end ADM.Quantum.HJ.TensorCubic
