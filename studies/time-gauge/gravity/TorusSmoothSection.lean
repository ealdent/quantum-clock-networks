import TorusSmoothMean

/-! # Projection of a recomputed smooth tensor on its own finite set of modes -/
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

variable {C : Set State} {F : Mat State} {G : Finset Site → Mat State}

def SpatialLimit (C : Set State) (G : Finset Site → Mat State) (F : Mat State) : Prop :=
  ∀ (a b : I) (js : List I) (ε : ℝ), 0 < ε → ∀ᶠ S in atTop, ∀ d ∈ C, ∀ x : Point,
    |eval x (partials js (G S d a b)) - eval x (partials js (F d a b))| < ε

theorem SpatialLimit.point (h : SpatialLimit C G F) (hd : d ∈ C) (a b : I) :
    SmoothLimit (fun S => G S d a b) (F d a b) := by
  intro js ε he
  filter_upwards [h a b js ε he] with S hS using hS d hd

theorem SpatialLimit.congr {G' : Finset Site → Mat State} {F' : Mat State}
    (h : SpatialLimit C G F) (hg : ∀ S, ∀ d ∈ C, G S d = G' S d)
    (hf : ∀ d ∈ C, F d = F' d) : SpatialLimit C G' F' := by
  intro a b js ε he
  filter_upwards [h a b js ε he] with S hS d hd x
  rw [← hg S d hd,← hf d hd]
  exact hS d hd x

theorem HasJets.section_limit (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y) :
    SpatialLimit C (fun S d => sectionField S (F (cutoff S d))) (fun d => projection (F d)) := by
  intro a b js ε he
  have lim := (hf.mean_limit hk hd js a b).abs.add
    ((hf.error_mass hk hd js.length).const_mul 2)
  rw [abs_zero,mul_zero,zero_add] at lim
  have e := eventually_comap.mp (lim.eventually (gt_mem_nhds he))
  filter_upwards [e] with S hs d hdc x
  exact (field_dist js a b x F (C:=C) (S,⟨d,hdc⟩)).trans_lt (hs (S,⟨d,hdc⟩) rfl)

#print axioms HasJets.section_limit
#print axioms SpatialLimit.point
end ADM.Quantum.TorusAtlas.Smooth
