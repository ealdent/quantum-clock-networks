import TensorCubicEdgeWeights
import EinsteinConeDivergence

/-! # The Einstein normalization above and below the critical lattice weight -/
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

namespace Edge
open Scan
variable {r : ℝ}

def gain (c : ℝ) (g : Triad) := Complex.I * V g * multiplier c (frequencies g)
def strength (c : ℝ) := Real.sqrt (2 * hubble c ^ 6)

theorem strength_pos (hc : c ≠ 0) : 0 < strength c := by
  have hh := Complex.ofReal_ne_zero.mp (rate_ne hc)
  unfold strength
  positivity

theorem gain_id (c : ℝ) (g : Triad) :
    ‖gain c g‖^2 * (frequencies g).prod^3 = |V g|^2 * strength c ^ 2 := by
  have hT := (frequencies g).prod_pos
  rw [gain,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,multiplier_sq,strength,Real.sq_sqrt (by positivity)]
  field_simp

theorem gain_lower (c : ℝ) (g : Triad)
    (hv : (1/200:ℝ) * (frequencies g).sum ^ 2 ≤ |V g|) :
    strength c / 200 ≤ ‖gain c g‖ * (frequencies g).prod := by
  let T := frequencies g
  have hs := (discrete g).sum
  have hT := T.prod_pos
  have hp : T.prod ≤ (T.sum^2)^2 := by
    rw [← pow_mul]
    exact ((le_abs_self _).trans (prod_bound T)).trans
      (pow_le_pow_right₀ hs (by decide))
  apply (mul_le_mul_iff_left₀ hT).mp
  change strength c / 200 * T.prod ≤ ‖gain c g‖ * T.prod * T.prod
  have hu : 0 ≤ strength c := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = (strength c / 200)^2 * T.prod * T.prod := by ring
    _ ≤ (strength c / 200)^2 * (T.sum ^ 2)^2 * T.prod := by gcongr
    _ = ((1/200:ℝ)*T.sum^2)^2 * strength c^2 * T.prod := by ring
    _ ≤ |V g|^2 * strength c^2 * T.prod := by gcongr
    _ = _ := by rw [← gain_id]; change ‖gain c g‖^2 * T.prod^3 * T.prod = _; ring

def corrected (s t c : ℝ) (f : ℝ → ℂ) (n : ℕ) (g : Triad) :=
  gain c g * remainder s t c f n (frequencies g)

def localTerm (c : ℝ) (f : ℝ → ℂ) (n : ℕ) (g : Triad) (r : ℝ) :=
  gain c g * tracePart c f n (frequencies g) r

theorem correct (hf : ContDiff ℝ ∞ f) (hc : c ≠ 0) (s t : ℝ) (n : ℕ) (g : Triad) :
    transition s t c f g - (localTerm c f n g t - localTerm c f n g s) =
      corrected s t c f n g := by
  change gain c g * contribution s t c f (frequencies g) - _ = _
  rw [expand hf hc s t n,localTerm,localTerm,corrected]
  ring

#print axioms gain_id
#print axioms gain_lower
#print axioms correct

end Edge

end Window

end ADM.Quantum.HJ.TensorCubic
