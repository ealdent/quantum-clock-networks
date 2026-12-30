import ModularTime.BandCalculus

noncomputable section
namespace ModularTime.Alarm
open MeasureTheory Set Real Filter
open scoped Topology

open scoped InnerProductSpace ComplexConjugate
open SpectrumTest CompactlySupported CompactlySupportedContinuousMap

namespace Band
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]


namespace Eval

variable {H : E →L[ℂ] E} (F : Eval H) (v : E)

def state : C_c(↥Range, ℝ) →ₗ[ℝ] ℝ where
  toFun f := (⟪v,F.val f.toContinuousMap v⟫_ℂ).re
  map_add' f g := by
    change (⟪v,F.val (f.toContinuousMap + g.toContinuousMap) v⟫_ℂ).re = _
    rw [map_add,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  map_smul' r f := by
    change (⟪v,F.val (r • f.toContinuousMap) v⟫_ℂ).re = _
    rw [map_smul,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
      Complex.re_ofReal_mul,RingHom.id_apply,smul_eq_mul]

def positive : C_c(↥Range, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (F.state v) (fun f b => F.nonneg (f := f.toContinuousMap) b v)

def law := (RealRMK.rieszMeasure (F.positive v)).map Subtype.val

instance law_finite : IsFiniteMeasure (F.law v) := by
  constructor
  rw [law,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ]
  exact (RealRMK.rieszMeasure_le_of_eq_one (F.positive v)
    (f := ContinuousMap.liftCompactlySupported (1 : TestFn)) (fun _ => zero_le_one)
      isCompact_univ (fun _ _ => rfl)).trans_lt ENNReal.ofReal_lt_top

theorem law_band : InBand (F.law v) :=
  (ae_map_iff measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
    (Eventually.of_forall (fun x => x.property))

theorem law_int {f : ℝ → ℝ} (h : Continuous f) :
    ∫ x, f x ∂F.law v = (⟪v,F.val ⟨fun x => f x,h.comp continuous_subtype_val⟩ v⟫_ℂ).re := by
  rw [law,integral_map measurable_subtype_coe.aemeasurable h.aestronglyMeasurable]
  let u : TestFn := ⟨_,h.comp continuous_subtype_val⟩
  exact RealRMK.integral_rieszMeasure (F.positive v) (ContinuousMap.liftCompactlySupported u)

theorem law_complex {f : ℝ → ℝ} (h : Continuous f) :
    ↑(∫ x, f x ∂F.law v) = ⟪v,F.val ⟨fun x => f x,h.comp continuous_subtype_val⟩ v⟫_ℂ := by
  rw [F.law_int v h,F.real]

end Eval

end Band
end ModularTime.Alarm

