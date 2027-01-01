import TorusAtlasProjectSmooth

/-! # Orthogonal projection on all smooth flat transverse traceless tensors -/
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

open TorusModuli (basis uniform_sum)
open LatticeAtlas (Expansion)
open LatticeChart (Cut)
variable {A H : Tensor R}

theorem mean_pair (x : Hom) (A : Tensor R) :
    avg (pair (uniform x) A) = ∑ j, x j * TorusModuli.project A j := by
  let D : Tensor R →ₗ[ℝ] ℝ :=
    { toFun := fun B => avg (pair B A)
      map_add' := fun B C => by rw [add_pair,map_add]
      map_smul' := fun r B => by rw [rate_pair,map_smul]; rfl }
  change D (uniform x) = _
  rw [uniform_sum,map_sum]
  simp only [map_smul]
  rfl

theorem expansion_pair {x : Data} {B : Tensor R} (hb : Expansion x B) (A : Tensor R) :
    HasSum (fun i => x i * readout A i) (avg (pair B A)) := by
  have h := hb.weak A
  simp only [← atom_pack,field_pair,pair_comm A] at h
  exact h

/-- Pair a smooth TT tensor against any smooth tensor by ordinary Fourier coordinates. -/
theorem test_modes (ha : Free H) (A : Tensor R) :
    HasSum (fun i => readout H i * readout A i)
      (avg (pair H A) - ∑ j, TorusModuli.project H j * TorusModuli.project A j) := by
  have e := expansion_pair (total_expansion (readout_rapid H)) A
  have p := congrArg (fun B => avg (pair B A)) (reconstruction ha)
  simp only [synth,add_pair,map_add,mean_pair] at p
  rw [← p,add_sub_cancel_left]
  exact e

theorem cut_iff : Cut A ↔ (∀ j, avg (pair (basis j) A) = 0) ∧
    (∀ i, avg (pair (atomTT i) A) = 0) := by
  constructor
  · intro e
    have u {B : Tensor R} (h : Free B) := e B h.sym h.trace h.div
    exact ⟨fun _ => u (Free.of_trig (TorusModuli.uniform_probe _).tt),fun i => u (atom_free i)⟩
  rintro ⟨h,w⟩ B hs ht hd
  have r := (test_modes (H:=B) ⟨hs,ht,hd⟩ A).tsum_eq
  simpa only [readout,TorusModuli.project,h,w,mul_zero,tsum_zero,Finset.sum_const_zero,sub_zero] using r.symm

/-- Spatial TT projection, including the five homogeneous modes. -/
def projection (A : Tensor R) := synth (TorusModuli.project A) (readout_rapid A)

theorem projection_free (A : Tensor R) : Free (projection A) := synth_free _ _

theorem projection_cut (A : Tensor R) : Cut (A - projection A) := by
  rw [cut_iff]
  constructor
  · intro i
    rw [pair_sub,map_sub,projection,synth_hom]
    exact sub_self _
  intro i
  rw [pair_sub,map_sub,projection,synth_wave]
  exact sub_self _

theorem projection_complement (h : Sym A) : Complement (A - projection A) := by
  refine ⟨fun i j => ?_,projection_cut _⟩
  simp only [Pi.sub_apply,h i j,(projection_free A).sym i j]

theorem projection_test (A : Tensor R) (ha : Free H) :
    avg (pair H (projection A)) = avg (pair H A) := by
  have e := projection_cut A H ha.sym ha.trace ha.div
  rw [pair_sub,map_sub] at e
  exact (sub_eq_zero.mp e).symm

theorem projection_unique (ha : Free H) (hc : Cut (A - H)) : H = projection A := by
  obtain ⟨e,w⟩ := cut_iff.mp hc
  simp only [pair_sub,map_sub,sub_eq_zero] at e w
  exact free_ext ha (projection_free A) (fun i => (e i).symm.trans (synth_hom (TorusModuli.project A) (readout_rapid A) i).symm)
    (fun i => (w i).symm.trans (synth_wave _ (readout_rapid A) i).symm)

#print axioms test_modes
#print axioms cut_iff
#print axioms projection_complement
#print axioms projection_unique
end ADM.Quantum.TorusAtlas.Project
