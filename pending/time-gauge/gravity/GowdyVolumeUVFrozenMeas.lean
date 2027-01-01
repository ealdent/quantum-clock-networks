import GowdyVolumeUVFrozenUnit
import GowdyVolumeUVFlowBase

/-! # Measurable frozen fibres and scalar packet sections -/

noncomputable section
namespace ADM.Gowdy.VolumeUV.Frozen
open Weyl (phase phase_norm phase_cont)
open MeasureTheory Filter ArealFourier
open scoped Topology
set_option maxHeartbeats 850000

/-- Frozen motion on the first `N` sites, with the other sites fixed. -/
def truncated (b t k : ℝ) (N : ℕ) : Product.Op Radiation :=
  Product.cutoff ground (fun n => fixedSite (shearRate (omega k n) b) t) N

theorem truncated_continuous (b t : ℝ) (N : ℕ) (x : Radiation) :
    ContinuousOn (fun k => truncated b t k N x) {k | k ≠ 0} := by
  let T := ↥{k : ℝ | k ≠ 0}
  have hc (i : ℕ) (y : Oscillator) :
      Continuous (fun j : T => fixedSite (shearRate (omega j.val i) b) t y) := by
    have hf : Continuous (fun j : T => (shearRate (omega j.val i) b,t)) := by
      simp only [shearRate_omega]
      exact (continuous_subtype_val.mul continuous_const).prodMk continuous_const
    have hne (j : T) : shearRate (omega j.val i) b ≠ 0 := by
      rw [shearRate_omega]
      exact mul_ne_zero j.property (by positivity)
    have h := (fixedSite_continuous y).comp_continuous hf (fun j => hne j)
    exact h
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_continuousAt.mpr
  intro k
  let U (j : T) (n : ℕ) := fixedSite (shearRate (omega j.val n) b) t
  exact Product.cutoff_tendsto (l := 𝓝 k) ground U (U k)
    (fun i y => (hc i y).tendsto k) N x

/-- A pointwise limit away from zero is strongly measurable for any choice
of value at zero. No separability assumption on the radiation space is needed. -/
theorem fixed_measurable (b t : ℝ) (x : Radiation) {Y : ℝ → Radiation}
    (hy : ∀ k : ℝ, k ≠ 0 → Tendsto (fun N => truncated b t k N x) atTop (𝓝 (Y k))) :
    StronglyMeasurable Y := by
  let T := ↥{k : ℝ | k ≠ 0}
  have hm : StronglyMeasurable (fun j : T => Y j.val) := by
    refine stronglyMeasurable_of_tendsto atTop
      (f := fun (N : ℕ) (j : T) => truncated b t j.val N x) ?_ ?_
    · exact fun N => (continuousOn_iff_continuous_restrict.mp
        (truncated_continuous b t N x)).stronglyMeasurable
    · exact tendsto_pi_nhds.mpr fun j => hy j.val j.property
  let p : ℝ → T := fun k => ⟨if k = 0 then 1 else k, by
    change (if k = 0 then (1:ℝ) else k) ≠ 0
    split
    · exact one_ne_zero
    · assumption⟩
  have hp : Measurable p :=
    (Measurable.ite measurableSet_eq measurable_const measurable_id).subtype_mk
  have he : Y = fun k : ℝ => if k = 0 then Y 0 else Y (p k).val := by
    funext k
    by_cases h : k = 0 <;> simp [p,h]
  rw [he]
  exact StronglyMeasurable.ite measurableSet_eq stronglyMeasurable_const (hm.comp_measurable hp)

theorem fixed_norm (b t k : ℝ) (x y : Radiation)
    (hy : Tendsto (fun N => truncated b t k N x) atTop (𝓝 y)) : ‖y‖ = ‖x‖ := by
  apply tendsto_nhds_unique hy.norm
  simp only [LinearIsometryEquiv.norm_map]
  exact tendsto_const_nhds

theorem fixed_section (s b : ℝ) (x : Radiation) {Y : ℝ → ℝ → Radiation}
    (hy : ∀ t k : ℝ, k ≠ 0 → Tendsto (fun N => truncated b t k N x) atTop (𝓝 (Y t k)))
    (p : Weyl.H) : ∃ X : ℝ → State,
      (∀ t, ∀ᵐ k : ℝ, X t k = p k • (Weyl.phase (k*(s*t)) • Y t k)) ∧
      ∀ t, ‖X t‖ = ‖tensor p x‖ := by
  let F (t k : ℝ) := p k • (phase (k*(s*t)) • Y t k)
  have hn (t : ℝ) : ∀ᵐ k : ℝ, ‖F t k‖ = ‖tensor p x k‖ := by
    have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne,tensor_ae p x] with k hk hp
    dsimp only [F]
    rw [hp,norm_smul,norm_smul,norm_smul,phase_norm,one_mul,fixed_norm b t k x _ (hy t k hk)]
  have hm (t : ℝ) : MemLp (F t) 2 (volume : Measure ℝ) := by
    have hφ : Continuous (fun k : ℝ => phase (k*(s*t))) :=
      phase_cont.comp (continuous_id.mul continuous_const)
    have hf : StronglyMeasurable (F t) :=
      (Lp.stronglyMeasurable p).smul
        (hφ.stronglyMeasurable.smul (fixed_measurable b t x (hy t)))
    exact (Lp.memLp (tensor p x)).of_le hf.aestronglyMeasurable ((hn t).mono fun _ h => h.le)
  refine ⟨fun t => (hm t).toLp (F t),fun t => (hm t).coeFn_toLp,fun t => ?_⟩
  rw [Lp.norm_def,Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [(hm t).coeFn_toLp,hn t] with k hk h
  exact (congrArg norm hk).trans h

#print axioms truncated
#print axioms truncated_continuous
#print axioms fixed_measurable
#print axioms fixed_norm
#print axioms fixed_section

end ADM.Gowdy.VolumeUV.Frozen
