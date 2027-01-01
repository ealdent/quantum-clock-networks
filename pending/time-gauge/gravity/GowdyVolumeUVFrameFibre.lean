import GowdyVolumeUVDerivative
import GowdyVolumeUVFlowBase

/-! # Measurable regular fibres and strong differentiation at launch -/
noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}

def wave (s A : ℝ) (v : Radiation) (b k : ℝ) : Radiation :=
  phase (k * (s*b-s*A)) • smoothTower k A b v

theorem wave_continuous (s A : ℝ) (x : Radiation) (k : ℝ) :
    Continuous (fun b => wave s A x b k) := by
  simp only [wave,smoothTower_apply]
  have h : Continuous (fun b => tower k A b ((chart k A).symm x)) :=
    (tower_times k ((chart k A).symm x)).comp (f := fun b : ℝ => (A,b))
      (continuous_const.prodMk continuous_id)
  have hh := chart_apply_joint.comp ((show Continuous (fun b : ℝ => (k,b)) by fun_prop).prodMk h)
  have hp := phase_cont.comp (show Continuous (fun b : ℝ => k*(s*b-s*A)) by fun_prop)
  exact hp.smul hh

theorem wave_measurable (s A : ℝ) (x : Radiation) (b : ℝ) :
    StronglyMeasurable (wave s A x b) := by
  let T := ↥{k : ℝ | k ≠ 0}
  let p : ℝ → T := fun k => ⟨if k = 0 then 1 else k, by
    change (if k = 0 then (1:ℝ) else k) ≠ 0
    split
    · exact one_ne_zero
    · assumption⟩
  have hp : Measurable p :=
    (Measurable.ite measurableSet_eq measurable_const measurable_id).subtype_mk
  have hc (v : Radiation) : Continuous (fun j : T => tower j.val A b v) := by
    apply continuous_iff_continuousAt.mpr
    intro j
    exact (tower_continuousAt (p := (j.val,A,b)) j.property v).comp
      (f := fun t : T => (t.val,A,b)) (continuous_subtype_val.continuousAt.prodMk_nhds
        continuousAt_const)
  have hj : Continuous (fun z : T × Radiation => tower z.1.val A b z.2) :=
    ArealSum.joint_of_strong
      (fun j : T => (tower j.val A b).toLinearIsometry.toContinuousLinearMap)
      hc (fun j v => ((tower j.val A b).norm_map v).le)
  have hi : Continuous (fun j : T => (chart j.val A).symm x) := by
    simp only [chart_symm]
    have hi := (chart_joint x).comp (show Continuous (fun j : T => (-j.val,A)) from
      continuous_subtype_val.neg.prodMk continuous_const)
    exact hi
  have hm : Continuous (fun j : T => wave s A x b j.val) := by
    simp only [wave,smoothTower_apply]
    have hp' := phase_cont.comp (show Continuous (fun j : T => j.val*(s*b-s*A)) from
      continuous_subtype_val.mul continuous_const)
    have ht := hj.comp ((continuous_id : Continuous (fun j : T => j)).prodMk hi)
    have he := chart_apply_joint.comp
      ((show Continuous (fun j : T => (j.val,b)) from continuous_subtype_val.prodMk continuous_const).prodMk ht)
    exact hp'.smul he
  have he : wave s A x b = fun k : ℝ =>
      if k = 0 then wave s A x b 0 else wave s A x b (p k).val := by
    funext k
    by_cases h : k = 0 <;> simp [p,h]
  rw [he]
  exact StronglyMeasurable.ite measurableSet_eq stronglyMeasurable_const
    (hm.comp_stronglyMeasurable hp.stronglyMeasurable)

theorem affine_phase (s A k : ℝ) :
    Differentiable ℝ (fun b : ℝ => phase (k*(s*b-s*A))) := by
  intro b
  have h := ((((hasDerivAt_id' b).const_mul s).sub_const (s*A)).const_mul k)
  exact (h.ofReal_comp.mul_const Complex.I).cexp.differentiableAt

theorem wave_launch (s A : ℝ) (f : Product.Word ground)
    (hf : ∀ n, ∃ z, f.val n = ray z) :
    ∀ᵐ k : ℝ, DifferentiableAt ℝ (fun b => wave s A (Product.ket f) b k) A := by
  have hne : ∀ᵐ k : ℝ, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with k hk
  exact (affine_phase s A k A).smul (smooth_word_ray hk A f hf)

#print axioms wave
#print axioms wave_continuous
#print axioms wave_measurable
#print axioms affine_phase
#print axioms wave_launch

end ADM.Gowdy.VolumeUV
