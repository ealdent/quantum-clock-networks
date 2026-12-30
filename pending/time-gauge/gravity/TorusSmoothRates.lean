import TorusSmoothRecompute

/-! # Compact-uniform spatial convergence of recomputed finite Hamiltonian rates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Smooth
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

open Project (Rapid readout projection sectionTT piece)
open TensorForm (K K_ge_one K_pos)
open LatticeAtlas (site)
open TorusMetric
variable {s c t : ℝ} {d : State} {u : Atlas s c} {S : Finset Site}

variable {C : Set State} (b : Gauge u)

theorem speed_jets : HasJets s u.t b.speed := fun hk hd => b.speed_jets hk hd

theorem speed_limit (hk : IsCompact C) (hd : ∀ d ∈ C, Ball s u.t d) :
    SpatialLimit C (fun S d => TorusModuli.field (u.flow S (project S d)).2.1) b.speed := by
  have hs : HasJets s u.t b.speed := speed_jets b
  refine (hs.section_limit hk hd).congr ?_ ?_
  · exact fun S d hd' => (speed_section b (hd d hd') S).symm
  exact fun d hd' => Project.reconstruction (b.isFree (hd _ hd'))

theorem force_limit (hm : HasJets s u.t b.canonicalMomentum)
    (hk : IsCompact C) (hd : ∀ d ∈ C, Ball s u.t d) :
    SpatialLimit C (fun S d => TorusModuli.field (u.flow S (project S d)).2.2)
      (fun d => projection (b.canonicalMomentum d)) := by
  refine (hm.section_limit hk hd).congr ?_ (fun _ _ => rfl)
  exact fun S d hd' => (force_section b (hd _ hd') S).symm

theorem speed_point (hd : Ball s u.t d) (i j : I) :
    SmoothLimit (fun S => TorusModuli.field (u.flow S (project S d)).2.1 i j)
      (b.speed d i j) :=
  (speed_limit b (C:={d}) isCompact_singleton (by simpa)).point (Set.mem_singleton _) _ _

theorem force_point (hm : HasJets s u.t b.canonicalMomentum)
    (hd : Ball s u.t d) (i j : I) :
    SmoothLimit (fun S => TorusModuli.field (u.flow S (project S d)).2.2 i j)
      (projection (b.canonicalMomentum d) i j) :=
  (force_limit b hm (C:={d}) isCompact_singleton (by simpa)).point (Set.mem_singleton _) _ _

#print axioms speed_limit
#print axioms force_limit
#print axioms speed_point
#print axioms force_point
end ADM.Quantum.TorusAtlas.Smooth
