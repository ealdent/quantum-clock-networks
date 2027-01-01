import SliceFluxTangent

/-! # Strong derivative of an ordinary rescaled Weyl curvature detector -/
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
open Tidal.Fock (Core)
open WaveSharp.Particles (H)

/-- Ordinary coordinate density against the two rescaled curvature
    blocks. The inverse removes the normal flux from the pairing. -/
def sample (T : R) (F : Data) (x : Core) : H := action T (inverseAt T F) x

def tangentDensity (T N : R) (F G : Data) : Data :=
  G + curlOp (N • inverseAt T F)

theorem cancel_inverse (h : Spacelike T) (N : R) (F G : Data) :
    invRate T N F G - rate T N (inverseAt T F) =
      inverseAt T (tangentDensity T N F G) := by
  unfold invRate tangentDensity
  rw [rate_eq h]
  simp only [inverseAt_eq h]
  apply gate_injective h
  rw [map_sub,gate_solve,map_smul,gate_evolve,gate_solve,curl_mul,smul_neg]
  abel

variable {F G : ℝ → Data}

theorem sample_deriv (h : Spacelike T) (N : R) (hf : Tangent F G) (x : Core) :
    HasDerivAt (fun s : ℝ => sample (T+s • N) (F s) x)
      (sample T (tangentDensity T N (F 0) (G 0)) x) 0 := by
  have hi := hf.inverse h N
  have he := action_deriv h N hi.raw hi.prime (hi.slope.mono fun _ he => he.velocity) x
  simpa only [_root_.zero_smul,add_zero,cancel_inverse h,sample] using he

theorem sample_affine (h : Spacelike T) (N : R) (A D : Data) (x : Core) :
    HasDerivAt (fun s : ℝ => sample (T+s • N) (A+s • D) x)
      (sample T (tangentDensity T N A D) x) 0 := by
  simpa only [_root_.zero_smul,add_zero] using sample_deriv h N (Tangent.line A D) x

theorem sample_fixed (h : Spacelike T) (N : R) (A : Data) (x : Core) :
    HasDerivAt (fun s : ℝ => sample (T+s • N) A x)
      (sample T (curlOp (N • inverseAt T A)) x) 0 := by
  simpa only [tangentDensity,smul_zero,add_zero,zero_add] using sample_affine h N A 0 x
#print axioms cancel_inverse
#print axioms sample_deriv
#print axioms sample_affine
#print axioms sample_fixed

end ADM.Slice.GraphFlux
