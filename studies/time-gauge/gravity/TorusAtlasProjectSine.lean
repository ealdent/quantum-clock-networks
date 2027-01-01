import TorusAtlasProjectDetect

/-! # Scalar Fourier detection with the constant mode encoded as a phase -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

theorem sine_zero {f : R} (h : ∀ k r, avg (sine k r * f) = 0) : f = 0 := by
  have e : sine 0 (Real.pi/2) = 1 := by
    apply eval_ext
    intro x
    simp [sine_eval,phase]
  apply scalar_modes
  · rw [mul_comm,← e]
    exact h _ _
  intro p b
  rw [mul_comm]
  exact h _ _

#print axioms sine_zero
end ADM.Quantum.TorusAtlas.Project
