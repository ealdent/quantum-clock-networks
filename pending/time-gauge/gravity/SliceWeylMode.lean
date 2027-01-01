import SliceWeylModePlane
import SliceWeylModeZero
import SliceWeylModePull

/-! # Tidal modes of a linearly perturbed de Sitter spacetime

The spatially flat chart uses conformal metric a² diag(-1,1,1,1).
The response is derived from spacetime curvature on the metric prescribed
by the TT oscillator. The Hamiltonian is an ADM second variation. -/
noncomputable section
namespace ADM.Slice.Tidal.Mode
open Quantum Filter Set
open scoped Real Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open TorusSpace HJ.Flow
open LatticeTT (Lattice TT freq turn)
open LocalHessian (sine cosine)
variable {c k : ℝ} {p : Lattice} {A : Tensor ℝ}

/-- The spatial perturbation in the curvature calculation is exactly the
TT tangent in the proved moving-ADM limit. -/
theorem spatial_direction (f : DeSitter.Mode c k) (p : Lattice) (A : Tensor ℝ)
    (r t : ℝ) (y : Point) (i j : I) :
    HasDerivAt (fun e => spacetime f p A r e t y (some i) (some j))
      (eval y ((unpack (f.x t • HJ.stretch (logScale c t) (LatticeTT.mode p A r))).1 i j)) 0 := by
  rw [stretch_component]
  simpa only [spacetime,metric,perturb,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    amplitude,lifted,one_mul] using
    ((((hasDerivAt_id' (0:ℝ)).mul_const (amplitude f p r t y * A i j)).const_add
      (flat (some i) (some j))).const_mul (size c t ^ 2))

/-- The local orthonormal tidal components, including the factor a⁻²
relative to the conformal tensor. -/
theorem local_solution (c : ℝ) (hp : p ≠ 0) (hA : TT p A) (C D r t : ℝ) (y : Point) :
    let f := DeSitter.solution c (freq p) (LatticeTT.freq_pos hp) C D
    let W := localWeyl f p A r t y
    electric W =
      (freq p ^ 2 * DeSitter.cosine c (freq p) C D t / (2 * size c t ^ 3) *
       eval y (sine p r)) • A ∧
    magnetic W =
      (freq p * DeSitter.sine c (freq p) C D t / (2 * size c t ^ 3) *
       eval y (cosine p r)) • turn p A := by
  dsimp only
  rw [localWeyl_eq _ _ hA.1,electric_scale,magnetic_scale,electric_solution _ hp hA,
    magnetic_solution _ hp hA,smul_smul,smul_smul]
  constructor <;> congr 1 <;> ring

/-- Every fixed conformal factor is allowed in the gauge argument.
Here f is the logarithm of its square root in a conformal-time chart. -/
theorem coordinate_invariance (v : DeSitter.Mode c k) (p : Lattice) (hA : Sym A)
    (r t : ℝ) (y : Point) {X : Vector4} {f : Function4} {z : One}
    (hX : ∀ i, ContDiffAt ℝ 3 (X i) z) (hf : ContDiffAt ℝ 3 f z) :
    size c t ^ 2 • linear (perturbDD v p A r t y +
      componentsDD (fun i j y => deriv (pull f X i j y) 0) z) = response v p A r t y := by
  rw [pull_invariant hX hf,response_eq _ _ hA]
  rfl

#print axioms spatial_direction
#print axioms local_solution
#print axioms coordinate_invariance
#print axioms adm_limit
#print axioms linearized_vacuum
#print axioms unit_determinant
#print axioms electric_solution
#print axioms magnetic_solution
#print axioms electric_zero
#print axioms magnetic_zero
end ADM.Slice.Tidal.Mode
