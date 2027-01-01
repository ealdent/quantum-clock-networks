import HalfUnitaryGraph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Exact strong derivative domain of lapse evolution -/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 230000

theorem line_joint (f : R) : Continuous (fun v : Space × ℝ => U (v.2 • f) v.1) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine ((strong_line f v.1).comp continuous_snd |>.tendsto v).congr_dist ?_
  simp only [Function.comp_apply,Isometry.dist_eq (LinearIsometryEquiv.isometry _)]
  simpa only [dist_self] using
    ((continuous_const (y:=v.1)).dist continuous_fst).tendsto v

theorem graph_integral (f : R) {x y : Space} (h : (x,y) ∈ fieldGraph f) (t : ℝ) :
    (∫ s in (0:ℝ)..t, (-Complex.I) • U (s • f) y) = U (t • f) x - x := by
  have hc : Continuous (fun y : Space => ∫ s in (0:ℝ)..t, (-Complex.I) • U (s • f) y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun y : Space => fun s : ℝ => (-Complex.I) • U (s • f) y)
      (continuous_const.smul (line_joint f)) _ _
  refine graph_induction f x y h
    (C:=fun v => (∫ s in (0:ℝ)..t, (-Complex.I) • U (s • f) v.2) = U (t • f) v.1 - v.1)
    (isClosed_eq (hc.comp continuous_snd)
      (((U (t • f)).continuous.comp continuous_fst).sub continuous_fst)) ?_
  intro p
  have hd : Continuous (fun s : ℝ => (-Complex.I) • U (s • f) (embed (field f*p))) :=
    continuous_const.smul (strong_line _ _)
  simpa only [zero_smul,U_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => U_deriv f p s)
      (hd.intervalIntegrable 0 t)

/-- The full derivative exists precisely on the graph closure of polynomial
multiplication. This identifies the self-adjoint operator with the actual
infinitesimal generator, including its domain. -/
theorem generator_iff (f : R) (x y : Space) (t : ℝ) :
    (x,y) ∈ fieldGraph f ↔
      HasDerivAt (fun s : ℝ => U (s • f) x) ((-Complex.I) • U (t • f) y) t := by
  constructor
  · intro h
    have hd : Continuous (fun s : ℝ => (-Complex.I) • U (s • f) y) :=
      continuous_const.smul (strong_line _ _)
    have he := intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable 0 t)
      hd.stronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
    simpa only [graph_integral f h,sub_add_cancel] using he.add_const x
  · intro h
    apply (graph_iff f x y).mpr
    intro p
    have k := h.inner ℂ (U_deriv f p t)
    simp only [LinearIsometryEquiv.inner_map_map,inner_smul_left,inner_smul_right,
      map_neg,Complex.conj_I,neg_neg] at k
    have e := k.unique (hasDerivAt_const t (⟪x,embed p⟫_ℂ))
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination e

theorem generator_zero_iff (f : R) (x y : Space) :
    (x,y) ∈ fieldGraph f ↔
      HasDerivAt (fun s : ℝ => U (s • f) x) ((-Complex.I) • y) 0 := by
  simpa only [zero_smul,U_zero] using generator_iff f x y 0

#print axioms graph_integral
#print axioms generator_iff
#print axioms generator_zero_iff
end ADM.Quantum.HalfFock
