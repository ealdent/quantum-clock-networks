import TorusSmoothDecay

/-! # Compact-uniform convergence of fixed test pairings -/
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

variable {C : Set State} {F : Mat State}

abbrev Trial (C : Set State) := Finset Site × ↥C

/-- The site set grows by inclusion while the input varies arbitrarily in C. -/
def trials (C : Set State) : Filter (Trial C) := comap Prod.fst atTop

theorem fst_limit (C : Set State) : Tendsto Prod.fst (trials C) atTop := tendsto_comap

def truncated (F : Mat State) (z : Trial C) := F (cutoff z.1 z.2.val)
def target (F : Mat State) (z : Trial C) := F z.2.val

theorem sum_zero {α ι : Type} {l : Filter α} (s : Finset ι) {v : ι → α → ℝ}
    (h : ∀ i ∈ s, Tendsto (v i) l (𝓝 0)) :
    Tendsto (fun a => ∑ i ∈ s, v i a) l (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum (a:=fun _ => (0:ℝ)) s h

theorem HasJets.single_test (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y) (a b : I) (g : R) :
    Tendsto (fun z => avg (g * (truncated F z a b - target F z a b))) (trials C) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let m := |avg (1 + g^2)| + 1
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [(fst_limit C).eventually (hf.spatial hk hd a b (div_pos he hm))] with z hz
  rw [Real.dist_eq,sub_zero]
  have e : avg (1 + g^2) < m := (le_abs_self _).trans_lt (lt_add_one _)
  exact (LatticeExact.test_bound _ _ (hz _ z.2.property)).trans_lt
    ((mul_lt_mul_of_pos_left e (div_pos he hm)).trans_eq (div_mul_cancel₀ _ hm.ne'))

theorem HasJets.test (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y) (A : Tensor R) :
    Tendsto (fun z => avg (pair A (truncated F z)) - avg (pair A (target F z)))
      (trials C) (𝓝 0) := by
  simp only [← map_sub,← pair_sub]
  simp only [pair,map_sum,Pi.sub_apply]
  exact sum_zero Finset.univ fun a _ => sum_zero Finset.univ fun b _ => hf.single_test hk hd a b (A a b)

#print axioms HasJets.test
end ADM.Quantum.TorusAtlas.Smooth
