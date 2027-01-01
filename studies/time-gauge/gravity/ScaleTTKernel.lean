import ScaleTTBase
import Bargmann

/-! # Smooth Hermitian symbols on the full gravitational chart -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeChart Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}

theorem radial_smooth (S : Finset Site) : ContDiff ℝ ∞ (radial (S:=S)) := by
  unfold radial
  simp only [Complex.normSq_apply]
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  fun_prop

variable (b : Frame) (u : LatticeChart.Chart S s c)

theorem kernel_smooth {z : Phase (Mode S)} (h : Inside s u.t (b.decode S z)) :
    ContDiffAt ℝ ∞ (kernel b u) z := by
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z
    (((radial_smooth S).contDiffAt.exp).mul ((u.smooth_H h).comp z (b.decode S).contDiff.contDiffAt))

theorem kernel_origin_smooth (h : Inside s u.t ((r,0,0) : Input S)) :
    ContDiffAt ℝ ∞ (kernel b u) (origin r) :=
  kernel_smooth b u (by rwa [b.decode_origin])

theorem kernel_real (z : Phase (Mode S)) : conj (kernel b u z) = kernel b u z :=
  Complex.conj_ofReal _

theorem kernel_zero (h : Inside s u.t ((r,0,0) : Input S)) :
    kernel b u (origin r) = 0 := by
  rw [kernel,b.decode_origin,u.zero_H h,mul_zero,Complex.ofReal_zero]

theorem matrix_zero (h : Inside s u.t ((r,0,0) : Input S)) :
    matrix b u r 0 0 = 0 := by
  rw [matrix,entry_zero,kernel_zero b u h]

#print axioms radial_smooth
#print axioms kernel_smooth
#print axioms kernel_origin_smooth
#print axioms matrix_zero

end ADM.Quantum.ScaleTT
