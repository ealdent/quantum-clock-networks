import TorusAtlasProjectTail

/-! # Uniform convergence and a sharp high-frequency test for all spatial derivatives -/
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

open TensorForm (K K_pos)
open LatticeAtlas (group_sites)
variable {x : Data}

theorem above_eventually (L : ℝ) : ∀ᶠ S : Finset Site in atTop, Above S L := by
  classical
  by_cases h : L ≤ 0
  · exact Eventually.of_forall (fun _ i _ => h.trans (K_pos _).le)
  have hl := lt_of_not_ge h
  have m := eventually_cofinite.mp (LatticeAtlas.reciprocal_sum.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / L^4 by positivity)))
  refine eventually_atTop.mpr ⟨m.toFinset.image LatticeAtlas.site,fun S hs i hi => ?_⟩
  by_contra! he
  apply hi
  apply hs
  refine Finset.mem_image.mpr ⟨idx i 0, m.mem_toFinset.mpr ?_,rfl⟩
  change ¬ 1 / loss (idx i 0) < 1 / L^4
  exact not_lt.mpr (one_div_le_one_div_of_le (loss_pos _) (pow_le_pow_left₀
    (K_pos _).le he.le 4))

theorem smooth_error (h : Hom) (hx : Rapid x) (a b : I) (js : List I) (m : ℕ) {ε : ℝ}
    (he : 0 < ε) : ∀ᶠ S : Finset Site in atTop, ∀ L : ℝ, 0 ≤ L → Above S L → ∀ y : Point,
    L^m * |eval y (partials js (sectionTT S h x a b)) - eval y (partials js (synth h hx a b))| < ε := by
  have v : Tendsto (fun S : Finset Site =>
      (∑' i, weighted x js m i) - ∑ i ∈ S, two (weighted x js m) i) atTop (𝓝 0) := by
    have t := tendsto_const_nhds (x := ∑' i, weighted x js m i) |>.sub
      (group_sites (weighted_sum hx js m).hasSum)
    rw [sub_self] at t
    exact t
  filter_upwards [v.eventually (gt_mem_nhds he)] with S hs L hl hu y
  exact (tail h hx a b js S y m hl hu).trans_lt hs

theorem smooth_synth (h : Hom) (hx : Rapid x) (a b : I) :
    SmoothLimit (fun S => sectionTT S h x a b) (synth h hx a b) := by
  intro js ε he
  filter_upwards [smooth_error h hx a b js 0 he,above_eventually 0] with S hs hu y
  simpa only [pow_zero,one_mul] using hs 0 le_rfl hu y

theorem smooth_reconstruction {A : Tensor R} (ha : Free A) (a b : I) :
    SmoothLimit (fun S => sectionTT S (TorusModuli.project A) (readout A) a b) (A a b) := by
  simpa only [reconstruction ha] using smooth_synth (TorusModuli.project A) (readout_rapid A) a b

#print axioms above_eventually
#print axioms smooth_error
#print axioms smooth_reconstruction
end ADM.Quantum.TorusAtlas.Project
