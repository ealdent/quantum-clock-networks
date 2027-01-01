import TorusAtlasProjectOrthogonal

/-! # From canonical coordinate tests to all chart variations -/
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

open TorusModuli (basis)
open LatticeAtlas (synthesis site)
variable {A H : Tensor R}

theorem frame_shear (j : Fin 5) : frame (shearUnit j) = basis j := by
  rw [frame_apply]
  change uniform (Pi.single j 1) + LatticeAtlas.synthesize 0 = _
  rw [map_zero,add_zero]
  rfl

theorem frame_wave (i : Index) : frame (modeUnit i) = atomTT i := by
  apply free_ext (frame_free _) (atom_free i)
  · intro j
    rw [frame_hom,basis,← field_pair,atom_pack,mean_vector]
    rfl
  intro j
  rw [← field_pair,← field_pair,atom_pack,atom_pack,frame_read]
  change coefficient (tone (site i) i.2.2) j = _
  rw [tone_coeff,mode_index]
  by_cases e : j = i
  · subst j
    rw [if_pos rfl,TensorForm.basis.1]
  rw [if_neg e,TensorForm.basis.2 e]

theorem frame_test (p : Coord) (A : Tensor R) :
    HasSum (fun i => coefficient p.2 i * readout A i)
      (avg (pair (frame p) A) - ∑ j, p.1 j * TorusModuli.project A j) := by
  rw [frame_apply,add_pair,map_add,mean_pair,add_sub_cancel_left]
  exact expansion_pair (synthesis _) _

def means (D : Coord → ℝ) : Hom := fun j => D (shearUnit j)
def modes (D : Coord → ℝ) : Data := fun i => D (modeUnit i)
def sectionD (D : Coord → ℝ) (S : Finset Site) := sectionTT S (means D) (modes D)

/-- Agreement on the five homogeneous and all nonzero coordinate directions. -/
def Matches (D : Coord → ℝ) (A : Tensor R) : Prop :=
  (∀ j, avg (pair (basis j) A) = D (shearUnit j)) ∧
  (∀ i, avg (pair (atomTT i) A) = D (modeUnit i))

theorem matches_of_all {D : Coord → ℝ} (h : ∀ p, avg (pair (frame p) A) = D p) :
    Matches D A := by
  exact ⟨fun j => by rw [← frame_shear,h],fun i => by rw [← frame_wave,h]⟩

theorem matches_unique {D : Coord → ℝ} (ha : Free A) (hh : Free H)
    (ma : Matches D A) (mh : Matches D H) : A = H :=
  free_ext ha hh (fun j => (ma.1 j).trans (mh.1 j).symm) (fun i => (ma.2 i).trans (mh.2 i).symm)

theorem rapid_of_matches {D : Coord → ℝ} (h : Matches D A) : Rapid (modes D) := by
  rw [← show readout A = modes D by exact funext h.2]
  exact readout_rapid _

theorem matches_limit {D : Coord → ℝ} (h : Matches D A) (a b : I) :
    SmoothLimit (fun S => sectionD D S a b) (projection A a b) := by
  have m : TorusModuli.project A = means D := funext h.1
  have w : readout A = modes D := funext h.2
  simp only [sectionD,← m,← w]
  exact smooth_synth _ (readout_rapid A) a b

theorem matches_reconstruction {D : Coord → ℝ} (ha : Free A) (h : Matches D A) (a b : I) :
    SmoothLimit (fun S => sectionD D S a b) (A a b) := by
  simpa only [projection,reconstruction ha] using matches_limit h a b

#print axioms frame_wave
#print axioms frame_test
#print axioms matches_reconstruction
end ADM.Quantum.TorusAtlas.Project
