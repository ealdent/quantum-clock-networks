import TorusSmoothSeries

/-! # The homogeneous sector of the reconstructed field -/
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

open TorusModuli (basis uniform_sum)
variable {C : Set State} {F : Mat State}

def meanJet (js : List I) (a b : I) (A : Tensor R) :=
  eval 0 (partials js (uniform (TorusModuli.project A) a b))

theorem constant_partials (js : List I) (x : Point) :
    eval x (partials js (1:R)) = eval 0 (partials js (1:R)) := by
  have e : partials js (1:R) = 1 ∨ partials js (1:R) = 0 := by
    induction js with
    | nil => exact Or.inl rfl
    | cons j js ih =>
      right
      change chart.d j (partials js (1:R)) = 0
      rcases ih with h | h
      · rw [h,Derivation.map_one_eq_zero]
      rw [h,map_zero]
  rcases e with h | h
  · rw [h,map_one,map_one]
  rw [h,map_zero,map_zero]

theorem meanJet_eq (js : List I) (a b : I) (x : Point) (A : Tensor R) :
    eval x (partials js (uniform (TorusModuli.project A) a b)) = meanJet js a b A := by
  simp only [meanJet,TorusModuli.uniform,map_smul,constant_partials js x]

theorem meanJet_diff (js : List I) (a b : I) (A B : Tensor R) :
    meanJet js a b A - meanJet js a b B =
      ∑ j, (avg (pair (basis j) A) - avg (pair (basis j) B)) *
        eval 0 (partials js (basis j a b)) := by
  simp only [meanJet,uniform_sum,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,
    smul_eq_mul,TorusModuli.project,sub_mul,Finset.sum_sub_distrib]

theorem HasJets.mean_limit (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y) (js : List I) (a b : I) :
    Tendsto (fun z => meanJet js a b (truncated F z) - meanJet js a b (target F z))
      (trials C) (𝓝 0) := by
  simp only [meanJet_diff]
  refine sum_zero Finset.univ (v:=fun j z => (avg (pair (basis j) (truncated F z)) -
    avg (pair (basis j) (target F z))) * eval 0 (partials js (basis j a b))) fun j _ => ?_
  simpa only [zero_mul] using
    (hf.test hk hd (basis j)).mul_const (eval 0 (partials js (basis j a b)))

theorem field_dist (js : List I) (a b : I) (x : Point) (F : Mat State) (z : Trial C) :
    |eval x (partials js (sectionField z.1 (truncated F z) a b)) -
      eval x (partials js (projection (target F z) a b))| ≤
      |meanJet js a b (truncated F z) - meanJet js a b (target F z)| +
        2 * mass js.length (error F z) := by
  simp only [sectionField,Project.projection,Project.synth,Pi.add_apply,map_add,
    meanJet_eq js a b x]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    (total_dist (rapid_keep _ (Project.readout_rapid _)) (Project.readout_rapid _) a b js x))

#print axioms HasJets.mean_limit
#print axioms field_dist
end ADM.Quantum.TorusAtlas.Smooth
