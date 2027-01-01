import TensorCubicDecay
import DeSitterWickBase

/-! # The exact signed frequency polynomial in every cubic creation and annihilation channel -/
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

def mark (j : Bool) (a : ℝ) : ℝ := if j then a else -a

theorem sign_amp (hc : c ≠ 0) (hk : 0 < k) (r : ℝ) (j : Bool) :
    signed j (Triad.amp c k r) = signed j (channel c k) * profile (mark j k) (path c r) := by
  rw [channel_phase hc hk]
  cases j
  · have hcon : conj (path c r) = -path c r := by
      simp only [path,point,map_div₀,Complex.conj_I,map_mul,Complex.conj_ofReal,neg_div]
    simp only [Wick.signed,mark,Bool.false_eq_true,if_false,profile,map_mul,map_add,map_one,
      Complex.conj_ofReal,← Complex.exp_conj,map_neg,hcon,Complex.ofReal_neg,neg_neg,
      mul_neg,neg_mul]
  · rfl

def tripleWave (c x y z r : ℝ) : ℂ :=
  profile x (path c r) * profile y (path c r) * profile z (path c r)

theorem tripleWave_eq (hc : c ≠ 0) (x y z r : ℝ) :
    tripleWave c x y z r =
      (1+(x+y+z : ℝ)*path c r+(x*y+y*z+z*x:ℝ)*(path c r)^2+
        (x*y*z:ℝ)*(path c r)^3) * oscillation c (x+y+z) r := by
  rw [oscillation,conformal hc]
  simp only [tripleWave,profile]
  rw [show -((x+y+z:ℝ):ℂ)*path c r = -(x:ℂ)*path c r + -(y:ℂ)*path c r +
    -(z:ℂ)*path c r by push_cast; ring,Complex.exp_add,Complex.exp_add]
  push_cast
  ring

theorem Bump.mixed (h : Bump s t f) (hc : c ≠ 0) (x y z : ℝ) :
    (∫ r in s..t, Window.raise c f r * tripleWave c x y z r) =
      mix s t c f (x+y+z) (x*y+y*z+z*x) (x*y*z) := by
  let v (j : ℕ) (r : ℝ) := Window.stencil c j f r * oscillation c (x+y+z) r
  have vi (j : ℕ) : IntervalIntegrable (v j) MeasureTheory.volume s t :=
    (((h.stencil hc j).regular.continuous).mul (oscillation_cont c _)).intervalIntegrable _ _
  have a := vi 0
  have b := (vi 1).const_mul ((x+y+z:ℝ):ℂ)
  have u := (vi 2).const_mul ((x*y+y*z+z*x:ℝ):ℂ)
  have d := (vi 3).const_mul ((x*y*z:ℝ):ℂ)
  have e (r : ℝ) : Window.raise c f r * tripleWave c x y z r =
      v 0 r + (x+y+z:ℝ) * v 1 r + (x*y+y*z+z*x:ℝ) * v 2 r + (x*y*z:ℝ) * v 3 r := by
    rw [tripleWave_eq hc]
    unfold v Window.stencil
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((a.add b).add u) d,intervalIntegral.integral_add (a.add b) u,
    intervalIntegral.integral_add a b,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  rfl

#print axioms sign_amp
#print axioms Bump.mixed

end Window

end ADM.Quantum.HJ.TensorCubic
