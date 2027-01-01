import TorusSmoothSpectrum

/-! # All polynomially weighted absolute coefficient errors for the actual finite flows -/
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

theorem velocity_spectrum (hk : IsCompact C) (hd : ∀ y ∈ C, Ball s u.t y) :
    RapidLimit C (fun S d => (u.flow S (project S d)).2.1) u.velocity := by
  obtain ⟨g⟩ := gauge_exists u
  have h : HasJets s u.t g.speed := speed_jets g
  exact h.rapid_limit hk hd (fun d hx => Project.matches_of_all (g.velocity (hd d hx)))
    (fun S d hx => speed_section g (hd d hx) S)

theorem force_spectrum (hm : HasJets s u.t b.canonicalMomentum)
    (hk : IsCompact C) (hd : ∀ y ∈ C, Ball s u.t y) :
    RapidLimit C (fun S d => (u.flow S (project S d)).2.2) u.force := by
  refine hm.rapid_limit hk hd ?_ (fun S d hx => force_section b (hd d hx) S)
  intro d hx
  exact Project.matches_of_all fun x => by rw [pair_comm]; exact b.force_pair (hd d hx) x

#print axioms velocity_spectrum
#print axioms force_spectrum
end ADM.Quantum.TorusAtlas.Smooth
