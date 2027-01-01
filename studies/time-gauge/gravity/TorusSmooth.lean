import TorusSmoothMetric

/-! # Convergence of both fields recomputed from the finite Hamiltonians -/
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

theorem recomputed_rates (hm : HasJets s u.t b.canonicalMomentum)
    (hk : IsCompact C) (hd : ∀ y ∈ C, Ball s u.t y) :
    SpatialLimit C (fun S d => TorusModuli.field (u.flow S (project S d)).2.1) b.speed ∧
    SpatialLimit C (fun S d => TorusModuli.field (u.flow S (project S d)).2.2)
      (fun d => projection (b.canonicalMomentum d)) ∧
    SpatialLimit C (metricTangent u) b.metric ∧
    RapidLimit C (fun S d => (u.flow S (project S d)).2.1) u.velocity ∧
    RapidLimit C (fun S d => (u.flow S (project S d)).2.2) u.force :=
  ⟨speed_limit b hk hd,force_limit b hm hk hd,metric_limit b hk hd,
    velocity_spectrum hk hd,force_spectrum b hm hk hd⟩

#print axioms recomputed_rates
end ADM.Quantum.TorusAtlas.Smooth
