import LatticeTTBasisBase
import LatticeTTRotation

/-! # Oscillations on arbitrary periodic time graphs -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
/-- Restrict a null plane phase (or a difference of two phases)
    to the actual periodic graph of conformal time T. -/
def arg (T : R) (w : ℝ) (p : Lattice) (r : ℝ) (x : Point) :=
  w * eval x T - LocalHessian.phase p x + r

theorem arg_smooth (T : R) (w : ℝ) (p : Lattice) (r : ℝ) :
    ContDiff ℝ ∞ (arg T w p r) :=
  ((contDiff_const.mul (smooth T)).sub
    (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))).add contDiff_const

theorem arg_step (T : R) (w : ℝ) (p : Lattice) (r : ℝ) (x : Point) (i : I) :
    arg T w p r (x + (2 * π) • axis i) = arg T w p r x - (p i:ℝ) * (2 * π) := by
  have he : eval (x+(2*π) • axis i) T = eval x T := periodic T i x
  rw [arg,arg,he,LocalHessian.phase_axis]
  ring

def S (T : R) (w : ℝ) (p : Lattice) (r : ℝ) : R :=
  ⟨fun x => Real.sin (arg T w p r x),(arg_smooth ..).sin,by
    intro i x
    simp only [arg_step,Real.sin_sub_int_mul_two_pi]⟩

def C (T : R) (w : ℝ) (p : Lattice) (r : ℝ) : R :=
  ⟨fun x => Real.cos (arg T w p r x),(arg_smooth ..).cos,by
    intro i x
    simp only [arg_step,Real.cos_sub_int_mul_two_pi]⟩

theorem S_eval (x : Point) (T : R) (w : ℝ) (p : Lattice) (r : ℝ) :
    eval x (S T w p r) = Real.sin (arg T w p r x) := rfl

theorem C_eval (x : Point) (T : R) (w : ℝ) (p : Lattice) (r : ℝ) :
    eval x (C T w p r) = Real.cos (arg T w p r x) := rfl

#print axioms arg_smooth
#print axioms arg_step
#print axioms S_eval
#print axioms C_eval

end ADM.Slice.GraphFlux
