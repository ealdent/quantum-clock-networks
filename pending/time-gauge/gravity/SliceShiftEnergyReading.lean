import SliceShift
import SliceSpectrum

/-! # A norm-differentiable sine meter moved by translations -/
noncomputable section
namespace ADM.Slice.Shift
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace BoundedContinuousFunction
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

private theorem sin_bound : ∃ C : ℝ, ∀ r, |Real.sin r| ≤ C :=
  ⟨1,Real.abs_sin_le_one⟩

private theorem cos_bound : ∃ C : ℝ, ∀ r, |Real.cos r| ≤ C :=
  ⟨1,Real.abs_cos_le_one⟩

def sine : H →L[ℂ] H := meter Real.sin Real.continuous_sin sin_bound
def cosine : H →L[ℂ] H := meter Real.cos Real.continuous_cos cos_bound

def sineView (t : ℝ) : H →L[ℂ] H :=
  view t Real.sin Real.continuous_sin sin_bound

def cosineView (t : ℝ) : H →L[ℂ] H :=
  view t Real.cos Real.continuous_cos cos_bound

theorem sineView_eq (t : ℝ) :
    sineView t = (Real.cos t : ℂ) • sine + (Real.sin t : ℂ) • cosine := by
  rw [sineView,view_multiplier,sine,cosine,meter,meter,
    ← map_smul,← map_smul,← map_add]
  congr 1
  apply BoundedContinuousFunction.ext
  intro x
  simp only [translated_apply,realSymbol_apply,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,smul_eq_mul,Real.sin_add,Complex.ofReal_add,
    Complex.ofReal_mul]
  ring

theorem cosineView_eq (t : ℝ) :
    cosineView t = (-(Real.sin t : ℂ)) • sine + (Real.cos t : ℂ) • cosine := by
  rw [cosineView,view_multiplier,sine,cosine,meter,meter,
    ← map_smul,← map_smul,← map_add]
  congr 1
  apply BoundedContinuousFunction.ext
  intro x
  simp only [translated_apply,realSymbol_apply,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,smul_eq_mul,Real.cos_add,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

theorem sineView_deriv (t : ℝ) : HasDerivAt sineView (cosineView t) t := by
  rw [cosineView_eq,show sineView = _ from funext sineView_eq]
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_cos t)
  have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
  simpa only [Complex.ofRealCLM_apply,Complex.ofReal_neg,Function.comp_def] using
    (hc.smul_const sine).fun_add (hs.smul_const cosine)

theorem cosineView_norm (t : ℝ) : ‖cosineView t‖ = 1 := by
  rw [cosineView,view_multiplier,multiplier_norm]
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.norm_le_of_nonempty]
    intro x
    rw [translated_apply,realSymbol_apply,Complex.norm_real,Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · have h := (translated t (realSymbol Real.cos Real.continuous_cos cos_bound)).norm_coe_le_norm (-t)
    simpa only [translated_apply,realSymbol_apply,neg_add_cancel,Real.cos_zero,
      Complex.ofReal_one,norm_one] using h

theorem sine_intertwine (s : ℝ) : unitary s * sineView s = sine * unitary s := by
  rw [sineView,view,sine,← mul_assoc,← mul_assoc,← unitary_add,add_neg_cancel,
    unitary_zero,one_mul]

theorem sine_hermitian : IsSelfAdjoint sine := meter_selfAdjoint _ _ _
theorem cosineView_hermitian (t : ℝ) : IsSelfAdjoint (cosineView t) :=
  view_selfAdjoint _ _ _ _
theorem sineView_commute (s t : ℝ) : Commute (sineView s) (cosineView t) :=
  view_commute _ _ _ _ _ _ _ _

#print axioms sineView_deriv
#print axioms cosineView_norm
#print axioms sine_intertwine
#print axioms sineView_commute
end ADM.Slice.Shift
