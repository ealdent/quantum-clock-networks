import TorusSmoothTrials

/-! # Convergence in every polynomially weighted absolute Fourier norm -/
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


private theorem bounded_tail {ι : Type} {v w : ι → ℝ} (hv : Summable v) (hw : Summable w)
    (h : ∀ i, |v i| ≤ w i) (J : Finset ι) :
    |(∑' i, v i) - ∑ i ∈ J, v i| ≤ (∑' i, w i) - ∑ i ∈ J, w i := by
  classical
  have mask (f : ι → ℝ) : HasSum (fun i => if i ∈ J then f i else 0) (∑ i ∈ J, f i) := by
    simpa only [Finset.sum_ite_mem,Finset.inter_self] using
      (hasSum_sum_of_ne_finset_zero (s:=J) (f:=fun i => if i ∈ J then f i else 0)
        (fun i hi => if_neg hi) : HasSum _ _)
  apply (hv.hasSum.sub (mask v)).norm_le_of_bounded (hw.hasSum.sub (mask w))
  intro i
  by_cases hi : i ∈ J
  · simp [hi]
  simpa only [if_neg hi,sub_zero,Real.norm_eq_abs] using h i

theorem dominated {α ι : Type} {l : Filter α} {f : α → ι → ℝ} {w : ι → ℝ}
    (hs : Summable w) (h : ∀ i, Tendsto (fun z => f z i) l (𝓝 0))
    (hb : ∀ᶠ z in l, ∀ i, |f z i| ≤ w i) :
    Tendsto (fun z => ∑' i, f z i) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have ht : Tendsto (fun J : Finset ι => (∑' i, w i) - ∑ i ∈ J, w i) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x:=∑' i, w i)).sub hs.hasSum
  obtain ⟨J,hJ⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  have hl : Tendsto (fun z => ∑ i ∈ J, f z i) l (𝓝 0) :=
    sum_zero J (v:=fun i z => f z i) fun i _ => h i
  filter_upwards [hb,Metric.tendsto_nhds.mp hl _ (half_pos he)] with z hz small
  have e := bounded_tail (hs.of_norm_bounded hz) hs hz J
  have e' : dist (∑' i, f z i) (∑ i ∈ J, f z i) < ε/2 := by
    rw [Real.dist_eq]
    exact e.trans_lt hJ
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add e' small).trans_eq (add_halves ε))

variable {C : Set State} {F : Mat State}

open Classical in
def keepModes (S : Finset Site) (x : Data) (i : Index) := if site i ∈ S then x i else 0

def error (F : Mat State) (z : Trial C) : Data :=
  keepModes z.1 (readout (truncated F z)) - readout (target F z)

theorem HasJets.error_fixed (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y) (i : Index) :
    Tendsto (fun z => error F z i) (trials C) (𝓝 0) := by
  refine (hf.test hk hd (atomTT i)).congr' ?_
  filter_upwards [(fst_limit C).eventually (eventually_ge_atTop ({site i}:Finset Site))] with z hz
  rw [error,Pi.sub_apply,keepModes,if_pos (Finset.singleton_subset_iff.mp hz)]
  rfl

def mass (n : ℕ) (x : Data) : ℝ := ∑' i, K i ^ n * |x i|

theorem HasJets.error_mass (hf : HasJets s t F) (hk : IsCompact C)
    (hd : ∀ y ∈ C, Ball s t y) (n : ℕ) :
    Tendsto (fun z => mass n (error F z)) (trials C) (𝓝 0) := by
  obtain ⟨B,hB,he⟩ := (hf.local_bound hk hd).decay (n+2)
  have summ := LatticeAtlas.reciprocal_sum.mul_right B
  apply dominated (f:=fun z i => K i ^ n * |error F z i|) (summ.add summ)
  · intro i
    simpa only [abs_zero,mul_zero] using (hf.error_fixed hk hd i).abs.const_mul (K i ^ n)
  filter_upwards [(fst_limit C).eventually he] with z hz i
  obtain ⟨h0,h1⟩ := hz _ z.2.property
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (K_pos i).le _) (abs_nonneg _)),error,Pi.sub_apply]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg (K_pos i).le n)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (h1.majorant i)
  rw [keepModes]
  split
  · exact h0.majorant i
  rw [abs_zero,mul_zero]
  exact mul_nonneg (one_div_nonneg.mpr (loss_pos _).le) hB

#print axioms dominated
#print axioms HasJets.error_mass
end ADM.Quantum.TorusAtlas.Smooth
