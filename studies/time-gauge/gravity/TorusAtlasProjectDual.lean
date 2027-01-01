import TorusAtlasProjectUnits

/-! # Smooth representation of a covector with convergent coordinate expansion -/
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

variable {A : Tensor R}

/-- Summability against every test, and agreement with the actual covector.
On the weighted supremum chart, finite-supported directions alone are not
norm-dense. The agreement clause is therefore material. -/
def Expanded (D : Coord →L[ℝ] ℝ) : Prop :=
  ∀ x : Sequence, HasSum (fun i => coefficient x i * modes D i) (D (0,x))

theorem shear_sum (D : Coord →L[ℝ] ℝ) (x : Hom) :
    D (x,0) = ∑ j, x j * means D j := by
  have e : ((x,0) : Coord) = ∑ j, x j • shearUnit j := by
    apply Prod.ext
    · funext k
      simp [Prod.fst_sum,shearUnit,Finset.sum_apply,Pi.single_apply]
    simp [Prod.snd_sum,shearUnit]
  rw [e,map_sum]
  simp only [map_smul,smul_eq_mul,means]

theorem expanded_test {D : Coord →L[ℝ] ℝ} (h : Expanded D) (p : Coord) :
    HasSum (fun i => coefficient p.2 i * modes D i)
      (D p - ∑ j, p.1 j * means D j) := by
  rw [← shear_sum,← map_sub,show p - (p.1,0) = (0,p.2) by exact Prod.ext (sub_self _) (sub_zero _)]
  exact h _

theorem matches_all {D : Coord →L[ℝ] ℝ} (h : Expanded D) (m : Matches D A) (p : Coord) :
    avg (pair (frame p) A) = D p := by
  have e := frame_test p A
  rw [show TorusModuli.project A = means D from funext m.1,show readout A = modes D from funext m.2] at e
  exact (sub_left_inj).mp (e.unique (expanded_test h p))

theorem smooth_iff {D : Coord →L[ℝ] ℝ} (h : Expanded D) :
    Rapid (modes D) ↔ ∃! A : Tensor R, Free A ∧ ∀ p, avg (pair (frame p) A) = D p := by
  constructor
  · intro hr
    have hm : Matches D (synth (means D) hr) := ⟨synth_hom _ _,synth_wave _ _⟩
    refine ⟨_,⟨synth_free _ _,matches_all h hm⟩,?_⟩
    rintro A ⟨ha,e⟩
    exact matches_unique ha (synth_free _ _) (matches_of_all e) hm
  rintro ⟨A,⟨_,e⟩,_⟩
  exact rapid_of_matches (matches_of_all e)

#print axioms matches_all
#print axioms smooth_iff
end ADM.Quantum.TorusAtlas.Project
