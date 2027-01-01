import GowdyVolumeFloorControl

/-! # Compactness with a bound depending on log area

At each member of a countable dense set the rates belong to a
different compact interval. A single subsequence converges there.
The local Lipschitz estimate supplies local uniform convergence. -/

noncomputable section
namespace ADM.Gowdy.VolumeFloor
open Filter Set MeasureTheory VolumeGraph VolumeRotor VolumeTrial VolumeSubtract
open scoped Topology InnerProductSpace NNReal
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

open TopologicalSpace
variable {hbar : ℝ} {g : ℝ → ℝ} {F : ℕ → ℝ → ℝ}

theorem compact_rate (hF : ∀ i, Controlled hbar (F i)) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧ Controlled hbar g ∧
      (∀ t, Tendsto (fun i => F (φ i) t) atTop (𝓝 (g t))) ∧
      TendstoLocallyUniformly (F ∘ φ) g atTop := by
  let K (j : ℕ) := Icc (0:ℝ) (cost hbar (denseSeq ℝ j))
  letI : ∀ j : ℕ, CompactSpace ↥(K j) := fun _ =>
    isCompact_iff_compactSpace.mp isCompact_Icc
  let v : ℕ → ∀ j : ℕ, ↥(K j) := fun i j => ⟨F i (denseSeq ℝ j),
    (hF i).nonneg _,(hF i).upper _⟩
  obtain ⟨y,φ,hφ,hy⟩ := CompactSpace.tendsto_subseq v
  have hc (j : ℕ) : CauchySeq (fun i => F (φ i) (denseSeq ℝ j)) := by
    have ht := continuous_subtype_val.tendsto (y j)
    exact (ht.comp (tendsto_pi_nhds.mp hy j)).cauchySeq
  choose g hg using fun t =>
    cauchySeq_tendsto_of_complete (VolumeLimit.all_cauchy (control hF) hc t)
  have hh : ∀ i, Controlled hbar ((F ∘ φ) i) := fun i => hF (φ i)
  exact ⟨φ,g,hφ,closed hh hg,hg,VolumeLimit.locally (control hh) hg⟩

def primitive (g : ℝ → ℝ) (t : ℝ) := ∫ a in (0:ℝ)..t, g a

theorem primitive_uniform (hF : ∀ i, Continuous (F i)) (hg : Continuous g)
    (hu : TendstoLocallyUniformly F g atTop) :
    TendstoLocallyUniformly (fun i => primitive (F i)) (primitive g) atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε p
  let r := |p|+1
  have hr : 0 < r := by unfold r; positivity
  have hp : p ∈ Ioo (-r) r := abs_lt.mp (lt_add_one _)
  have h₀ : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  have hs := tendstoLocallyUniformly_iff_forall_isCompact.mp hu (Icc (-r) r) isCompact_Icc
  refine ⟨Icc (-r) r,Icc_mem_nhds hp.1 hp.2,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hs (ε/2/r) (by positivity)] with i hi t ht
  rw [dist_eq_norm,primitive,primitive,
    ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) ((hF i).intervalIntegrable _ _)]
  have he (q : ℝ) (hq : q ∈ uIoc 0 t) : ‖g q - F i q‖ ≤ ε/2/r := by
    rw [← dist_eq_norm]
    exact (hi q (uIcc_subset_Icc h₀ ht (uIoc_subset_uIcc hq))).le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const he).trans_lt ?_
  rw [sub_zero]
  refine (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity : 0 ≤ ε/2/r)).trans_lt ?_
  rw [div_mul_cancel₀ _ hr.ne']
  exact half_lt_self hε

#print axioms compact_rate
#print axioms primitive
#print axioms primitive_uniform

end ADM.Gowdy.VolumeFloor
