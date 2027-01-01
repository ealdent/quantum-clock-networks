import ShapeProfiles
import Mathlib.Analysis.Calculus.DSlope

/-! A logarithm variation valid in the compact-cell sense. Hence one may
differentiate the clock under the spatial average as well as at a point. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


theorem log_variation {F : ℝ → R} {f d : R} (h : Variation F f) (p : Positive (F 0))
    (hd : ∀ x, eval x d = eval x f / eval x (F 0)) :
    Variation (fun t => logField (F t)) d := by
  intro x
  let a (y : ℝ × Point) := eval y.2 (F 0)
  let b (y : ℝ × Point) := eval y.2 (F y.1)
  have hc : ContinuousAt (fun y => b y / a y) (0,x) :=
    (h.joint x).div (Variation.fixed (F 0) x) (p x).ne'
  have h0 : b (0,x) / a (0,x) = 1 := div_self (p x).ne'
  have hδ : ContinuousAt (dslope Real.log 1) (b (0,x) / a (0,x)) := by
    rw [h0,continuousAt_dslope_same]
    exact Real.differentiableAt_log one_ne_zero
  refine (((h x).div (Variation.fixed (F 0) x) (p x).ne').mul
    (hδ.comp (f := fun y => b y / a y) hc)).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.tendsto.eventually (h.positive p)] with y hy
  have ha : 0 < a y := p y.2
  have hb : 0 < b y := hy y.2
  simp only [Pi.div_apply]
  by_cases ht : y.1 = 0
  · simp only [a,b,Function.comp_apply,ht,secant_zero,hd,div_self (p y.2).ne',
      dslope_same,Real.deriv_log,inv_one,mul_one]
  · rw [secant_eval _ _ _ ht,secant_eval _ _ _ ht,log_eval p,log_eval hy]
    have e := sub_smul_dslope Real.log 1 (b y / a y)
    rw [smul_eq_mul,Real.log_div hb.ne' ha.ne',Real.log_one,sub_zero] at e
    change (Real.log (b y) - Real.log (a y)) / y.1 =
      ((b y - a y) / y.1 / a y) * dslope Real.log 1 (b y / a y)
    rw [← e]
    field_simp

theorem dir_real (X : Vec R) (a : R) (r : ℝ) :
    chart.dir X (r • a) = r • chart.dir X a := by
  rw [Electric.Chart.dir,Electric.Chart.dir,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hd : chart.d i (r • a) = r • chart.d i a := (chart.d i).toLinearMap.map_smul r a
  rw [hd,mul_smul_comm]

#print axioms log_variation
end ADM.Quantum.ShapeTime
