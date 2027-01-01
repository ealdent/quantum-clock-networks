import TorusAtlasGenerator
import TorusAtlasTail
import TorusAtlasUnique

/-! # The full weighted TT atlas and its Hamiltonian derivative limits

This module imports all of TorusAtlas. The theorem below combines an actual
infinite and neutral example with the convergence of two entire spectra.
Read the local hypotheses and topology in TorusAtlas.md.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas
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
variable {s c t : ℝ} {d : State}

/-- At every reference log scale and for every nonzero branch there is an
infinite exact vacuum datum, with nonzero shear in every direction. All its finite
sections are exact vacuum data, even though the normalized input sequence
is not the norm limit of its finite sections. -/
theorem infinite_example (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ u : Atlas s c, Ball s u.t u.tail ∧
      LatticeExact.Vacuum c (u.z u.tail) (u.W u.tail) ∧
      (∀ i : Fin 5, 0 < avg (pair (TorusModuli.basis i) (u.q u.tail)) ∧
        0 < avg (pair (TorusModuli.basis i) (u.P u.tail))) ∧
      (∀ i : Index, 0 < pairing (TensorForm.vector i) (packT (u.q u.tail)) ∧
        0 < pairing (TensorForm.vector i) (packT (u.P u.tail))) ∧
      (∀ S, LatticeExact.Vacuum c (u.z (cutoff S u.tail)) (u.W (cutoff S u.tail)) ∧
        u.t / 2 ≤ ‖(cutoff S u.tail).2.1.2 - u.tail.2.1.2‖) ∧
      Tendsto (fun S => weighted (LatticeChart.extend (u.flow S (project S u.tail)).2.1.2 -
        (fun i => u.velocity u.tail (modeUnit i)))) atTop (𝓝 0) ∧
      Tendsto (fun S => weighted (LatticeChart.extend (u.flow S (project S u.tail)).2.2.2 -
        (fun i => u.force u.tail (modeUnit i)))) atTop (𝓝 0) := by
  obtain ⟨u⟩ := atlas_exists s hc
  have ht : ∀ d ∈ ({u.tail} : Set State), Ball s u.t d := by simpa using u.tail_inside
  exact ⟨u,u.tail_inside,u.tail_vacuum,u.all_shears,u.all_modes,
    fun S => ⟨u.cutoff_vacuum S,u.tail_gap S⟩,
    (u.velocity_strong isCompact_singleton ht).point (Set.mem_singleton _),
    (u.force_strong isCompact_singleton ht).point (Set.mem_singleton _)⟩

#print axioms infinite_example
#print axioms Atlas.no_lipschitz
#print axioms Atlas.H_jets
#print axioms Atlas.W_jets
#print axioms Atlas.canonical
end ADM.Quantum.TorusAtlas
