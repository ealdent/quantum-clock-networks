import GravConditional
import GowdyHistoryObservable
import GowdyHistoryTopology

/-! # Log-clock chart for the whole joint Hilbert space -/

noncomputable section
namespace ADM.Quantum.GravJoint.Rig
open MeasureTheory Set Filter Polynomial
open HalfFock.Dilation (Weighted μ WJ WJ_ae weight amp amp_pos law_integrable law_integral)
open Conditional
open Gowdy.History
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2360

abbrev LogSpace := Kin Weighted
abbrev Domain := tests Weighted

def rawChart (f : ℝ → Weighted) (x : ℝ) : Weighted := (weight x:ℂ) • f (Real.exp x)

private theorem chart_mem_iff (f : ℝ → Weighted) (hf : StronglyMeasurable f) :
    MemLp f 2 μ ↔ MemLp (rawChart f) 2 volume := by
  have hw : Continuous (fun x => (weight x:ℂ)) := by unfold weight amp; fun_prop
  have hm : StronglyMeasurable (rawChart f) :=
    hw.stronglyMeasurable.smul (hf.comp_measurable Real.measurable_exp)
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,law_integrable]
  simp only [rawChart,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,smul_eq_mul]

private theorem chart_mem (v : Space) : MemLp (rawChart v) 2 volume :=
  (chart_mem_iff v (Lp.stronglyMeasurable v)).mp (Lp.memLp v)

private def imageOf (v : Space) : LogSpace := (chart_mem v).toLp _

private theorem imageOf_ae (v : Space) : ⇑(imageOf v) =ᵐ[volume] rawChart v :=
  (chart_mem v).coeFn_toLp

private def chartMap : Space →ₗᵢ[ℂ] LogSpace where
  toFun := imageOf
  map_add' a b := by
    apply Lp.ext
    filter_upwards [imageOf_ae (a+b),imageOf_ae a,imageOf_ae b,Lp.coeFn_add (imageOf a) (imageOf b),
      Rate.exp_ae.mp (Lp.coeFn_add a b)] with x h i j k l
    rw [h,k,Pi.add_apply,i,j,rawChart,l,Pi.add_apply,smul_add]
    rfl
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [imageOf_ae (c • a),imageOf_ae a,Lp.coeFn_smul c (imageOf a),
      Rate.exp_ae.mp (Lp.coeFn_smul c a)] with x h i k l
    simp only [RingHom.id_apply,h,k,Pi.smul_apply,i,rawChart,l]
    exact smul_comm _ _ _
  norm_map' v := by
    change ‖imageOf v‖ = ‖v‖
    refine Eq.trans ?_ ((HalfFock.Dilation.logChart.norm_map _).trans (Rate.envelope_norm v))
    apply le_antisymm
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [imageOf_ae v,HalfFock.Dilation.logChart_ae (Rate.envelope v),
        Rate.exp_ae.mp (Rate.envelope_ae v)] with x h e d
      simp [h,e,rawChart,HalfFock.Dilation.pull,d,norm_smul]
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [imageOf_ae v,HalfFock.Dilation.logChart_ae (Rate.envelope v),
        Rate.exp_ae.mp (Rate.envelope_ae v)] with x h e d
      simp [h,e,rawChart,HalfFock.Dilation.pull,d,norm_smul]

private theorem chart_surjective : Function.Surjective chartMap := by
  intro y
  let f := fun t : ℝ => ((weight (Real.log t):ℂ)⁻¹) • y (Real.log t)
  have hf : StronglyMeasurable f := by
    have hw : Measurable (fun t => ((weight (Real.log t):ℂ)⁻¹)) := by
      unfold weight amp
      fun_prop
    exact hw.stronglyMeasurable.smul ((Lp.stronglyMeasurable y).comp_measurable Real.measurable_log)
  have he : rawChart f = ⇑y := by
    funext x
    rw [rawChart]
    simp only [f,Real.log_exp]
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (amp_pos 1 x).ne') _
  have h : MemLp f 2 μ := (chart_mem_iff f hf).mpr (he.symm ▸ Lp.memLp y)
  refine ⟨h.toLp _,?_⟩
  apply Lp.ext
  filter_upwards [imageOf_ae (h.toLp _),Rate.exp_ae.mp h.coeFn_toLp] with x a b
  change imageOf (h.toLp _) x = _
  rw [a,rawChart,b]
  exact congrFun he x

def chart : Space ≃ₗᵢ[ℂ] LogSpace := LinearIsometryEquiv.ofSurjective chartMap chart_surjective

theorem chart_ae (v : Space) :
    ⇑(chart v) =ᵐ[volume] fun x => (weight x:ℂ) • v (Real.exp x) := imageOf_ae v

theorem chart_scale (a : ℝ) (v : Space) : chart (Rate.scale a v) = shift (-a) (chart v) := by
  apply Lp.ext
  filter_upwards [chart_ae (Rate.scale a v),Rate.exp_ae.mp (Rate.scale_ae a v),
    shift_ae (-a) (chart v),
    (measurePreserving_sub_right volume (-a)).quasiMeasurePreserving.ae (chart_ae v)]
    with x h e i j
  rw [h,e,i,j,sub_neg_eq_add,smul_smul,HalfFock.Dilation.weight_add,Complex.ofReal_mul,
    Real.exp_add,mul_comm (Real.exp x)]

theorem chart_tensor (p : ℂ[X]) (y : Weighted) :
    ⇑(chart (tensor (WJ p) y)) =ᵐ[volume] fun x => HalfFock.Dilation.raw p x • y := by
  filter_upwards [chart_ae (tensor (WJ p) y),Rate.exp_ae.mp (tensor_ae (WJ p) y),
    Rate.exp_ae.mp (WJ_ae p)] with x h e a
  rw [h,e,a,smul_smul,HalfFock.Dilation.raw]

#print axioms chart
#print axioms chart_scale
#print axioms chart_tensor
end ADM.Quantum.GravJoint.Rig
