import ReciprocalFloor
import ForcedMeasureBase
import WeightOrderGeometry

/-! # Two residual spatial shifts control escape from every fixed volume interval -/
noncomputable section
namespace ADM.Quantum.Reciprocal
open TorusSpace Wheeler HJ Half Weight
open Positivity (axisShift axis_dir)
set_option synthInstance.maxHeartbeats 245000
set_option maxHeartbeats 1100000

variable {A B : L} {r : ℝ}

open MeasureTheory Filter
open scoped Topology

def defect (ℓ : Wave →ₗ[ℂ] ℂ) := ‖ℓ (hit metric.w (cs 0) (sn 0))‖ +
    ‖ℓ (hit metric.w (sn 0) (cs 0))‖

theorem inverse_le (ℓ : Wave →ₗ[ℂ] ℂ) : (ℓ (atom metric.w)).re ≤ defect ℓ := by
  have h := congrArg ℓ (two_shifts reciprocal_density)
  rw [map_sub,map_smul,Complex.ofReal_one,mul_one,smul_eq_mul] at h
  have b := norm_sub_le (ℓ (hit metric.w (cs 0) (sn 0))) (ℓ (hit metric.w (sn 0) (cs 0)))
  rw [h,norm_mul,norm_neg,Complex.norm_I,one_mul] at b
  exact (Complex.re_le_norm _).trans b

theorem strict (z : Q) : 0 < ((atom metric.w).val z).re := by
  rw [atom_apply,Complex.ofReal_re]
  exact pos_of_mul_pos_right (zero_lt_one.trans_le (volume_inverse_bound z)) (volume_positive z).le

theorem threshold (z : Q) (R : ℝ) (h : region.calculus.value z metric.v ≤ R) :
    1 ≤ R * ((atom metric.w).val z).re := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (strict z).le)
  rw [atom_apply,Complex.ofReal_re]
  exact volume_inverse_bound z

section Single
variable {Ω : Type*} [MeasurableSpace Ω] {W : Submodule ℂ Wave} {ℓ : Wave →ₗ[ℂ] ℂ}
  {μ : Measure Ω} {σ : Ω → Q} [IsProbabilityMeasure μ] (k : Forced.Law W ℓ μ σ)
  (hw : atom metric.w ∈ W)
include k hw

theorem defect_pos : 0 < defect ℓ := by
  exact (k.strict_pos hw strict).trans_le (inverse_le ℓ)

theorem mass (R : ℝ) (hr : 0 ≤ R) :
    μ.real {x | region.calculus.value (σ x) metric.v ≤ R} ≤ R * defect ℓ := by
  let F := fun x => ((atom metric.w).val (σ x)).re
  have hi : Integrable F μ := (k.integrable hw).re
  have hs : {x | region.calculus.value (σ x) metric.v ≤ R} ⊆ {x | 1 ≤ R * F x} :=
    fun x hx => threshold (σ x) R hx
  have b := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg hr (strict (σ x)).le) (hi.const_mul R) 1
  have he : (ℓ (atom metric.w)).re = ∫ x, F x ∂μ := k.re_eval hw
  rw [one_mul,integral_const_mul,← he] at b
  exact (measureReal_mono hs).trans (b.trans (mul_le_mul_of_nonneg_left (inverse_le ℓ) hr))

end Single

theorem escape {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {W : ι → Submodule ℂ Wave} {ℓ : ι → Wave →ₗ[ℂ] ℂ}
    {μ : ∀ i, Measure (Ω i)} {σ : ∀ i, Ω i → Q} [∀ i, IsProbabilityMeasure (μ i)]
    {l : Filter ι} (h : ∀ i, Forced.Law (W i) (ℓ i) (μ i) (σ i))
    (hw : ∀ i, atom metric.w ∈ W i)
    (h0 : Tendsto (fun i => defect (ℓ i)) l (𝓝 0)) (R : ℝ) (hr : 0 ≤ R) :
    Tendsto (fun i => (μ i).real {x | region.calculus.value (σ i x) metric.v ≤ R}) l (𝓝 0) := by
  have hR := h0.const_mul R
  rw [mul_zero] at hR
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
    (fun _ => measureReal_nonneg) (fun i => mass (h i) (hw i) R hr)

#print axioms inverse_le
#print axioms strict
#print axioms defect_pos
#print axioms mass
#print axioms escape
end ADM.Quantum.Reciprocal
