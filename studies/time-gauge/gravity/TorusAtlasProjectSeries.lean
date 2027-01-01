import TorusAtlasProjectJet

/-! # All smooth TT tests, including tests beyond the analytic input class -/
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

open LatticeExact (sum_three sum_mean)
open TorusModuli (basis uniform_probe project_uniform)
open LatticeAtlas (Expansion)
variable {x : Data}

theorem term_free (x : Data) (i : Index) : Free (piece x i) := (atom_free i).scale _

theorem total_free (hx : Rapid x) : Free (total hx) := by
  constructor
  · intro a b
    apply eval_ext
    intro y
    have e := value_sum hx a b y
    simp_rw [show ∀ i, piece x i a b = piece x i b a from fun i => (term_free x i).sym a b] at e
    exact e.unique (value_sum hx _ _ _)
  · apply eval_ext
    intro y
    have e : HasSum (fun i => eval y (pair delta (piece x i))) (eval y (pair delta (total hx))) := by
      simp only [pair_delta,diag,map_sum]
      exact sum_three fun a => value_sum hx a a y
    simp_rw [show ∀ i, pair delta (piece x i) = 0 from fun i => (term_free x i).trace,map_zero] at e
    rw [map_zero]
    exact e.unique hasSum_zero
  · funext b
    apply eval_ext
    intro y
    have e : HasSum (fun i => eval y (divT chart (piece x i) b))
        (eval y (divT chart (total hx) b)) := by
      simp only [divT,map_sum]
      exact sum_three fun a => jet_sum hx a b [a] y
    simp_rw [show ∀ i, divT chart (piece x i) = 0 from fun i => (term_free x i).div,
      Pi.zero_apply,map_zero] at e
    rw [Pi.zero_apply,map_zero]
    exact e.unique hasSum_zero

theorem total_expansion (hx : Rapid x) : Expansion x (total hx) := by
  refine ⟨fun a b y => value_sum hx a b y,?_⟩
  intro B
  have h : HasSum (fun i => avg (pair B (piece x i))) (avg (pair B (total hx))) := by
    simp only [pair,map_sum]
    exact sum_three fun a => sum_three fun b =>
      sum_mean (a := fun i => piece x i a b) (b:=total hx a b)
        (value_sum hx a b) (bound_sum hx []) (fun i y => jet_bound x a b [] i y) _
  simp only [← field_pair,piece,map_smul,atom_pack,smul_eq_mul] at h
  exact h

theorem total_mean (hx : Rapid x) (j : Fin 5) : avg (pair (basis j) (total hx)) = 0 := by
  have e := (total_expansion hx).weak (basis j)
  rw [← field_pair,← e.tsum_eq]
  simp only [basis,mean_vector,mul_zero,tsum_zero]

def synth (h : Hom) {x : Data} (hx : Rapid x) : Tensor R := uniform h + total hx

theorem synth_free (h : Hom) (hx : Rapid x) : Free (synth h hx) :=
  (Free.of_trig (uniform_probe h).tt).add (total_free hx)

theorem synth_hom (h : Hom) (hx : Rapid x) (j : Fin 5) :
    avg (pair (basis j) (synth h hx)) = h j := by
  rw [synth,pair_add,map_add,total_mean,add_zero]
  exact congrFun (project_uniform h) j

theorem synth_wave (h : Hom) (hx : Rapid x) (i : Index) :
    avg (pair (atomTT i) (synth h hx)) = x i := by
  rw [synth,pair_add,map_add,pair_comm (atomTT i) (uniform h),← field_pair,← field_pair,
    atom_pack,mean_vector,zero_add]
  exact (total_expansion hx).read _

#print axioms total_free
#print axioms total_expansion
#print axioms synth_hom
#print axioms synth_wave
end ADM.Quantum.TorusAtlas.Project
