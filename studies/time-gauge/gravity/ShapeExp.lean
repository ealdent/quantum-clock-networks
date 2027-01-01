import ShapeMoving

/-! Exponentiating an arbitrary smooth profile preserves differentiability
of every spatial jet. In the induction, extra differentiated factors are
absorbed into an arbitrary multiplier. -/
noncomputable section
namespace ADM.Quantum.ShapeTime
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open Contact

theorem d_exp (i : I) (f : R) :
    chart.d i (expField f) = expField f * chart.d i f := by
  apply eval_ext
  intro x
  have h := hasDerivAt_axis i (expField f) x 0
  have d := hasDerivAt_axis i f x 0
  simp only [zero_smul,add_zero,exp_eval] at h d
  rw [map_mul,exp_eval]
  simpa only [zero_smul,add_zero] using h.unique d.exp

theorem exp_variation {F : ℝ → R} {f : R} (h : Variation F f) :
    Variation (fun t => expField (F t)) (expField (F 0) * f) := by
  intro x
  let a (y : ℝ × Point) := eval y.2 (F 0)
  let b (y : ℝ × Point) := eval y.2 (F y.1)
  have hc : ContinuousAt (fun y => b y - a y) (0,x) :=
    (h.joint x).sub (Variation.fixed (F 0) x)
  have h0 : b (0,x) - a (0,x) = 0 := sub_self _
  have hδ : ContinuousAt (dslope Real.exp 0) (b (0,x) - a (0,x)) := by
    rw [h0,continuousAt_dslope_same]
    exact Real.differentiableAt_exp
  refine (((Variation.fixed (expField (F 0)) x).mul (h x)).mul
    (hδ.comp (f:=fun y => b y - a y) hc)).congr_of_eventuallyEq ?_
  filter_upwards with y
  simp only [Function.comp_apply,exp_eval]
  by_cases ht : y.1 = 0
  · simp only [a,b,ht,sub_self,secant_zero,map_mul,exp_eval,dslope_same,
      Real.deriv_exp,Real.exp_zero,mul_one]
  rw [secant_eval _ _ _ ht,secant_eval _ _ _ ht,exp_eval,exp_eval]
  have e := sub_smul_dslope Real.exp 0 (b y - a y)
  rw [sub_zero,smul_eq_mul,Real.exp_zero,Real.exp_sub] at e
  change (Real.exp (b y) - Real.exp (a y)) / y.1 =
      Real.exp (a y) * ((b y - a y) / y.1) * dslope Real.exp 0 (b y - a y)
  rw [show Real.exp (a y) * ((b y - a y) / y.1) * dslope Real.exp 0 (b y - a y) =
    Real.exp (a y) * ((b y - a y) * dslope Real.exp 0 (b y - a y)) / y.1 by ring,e]
  have hp := (Real.exp_pos (a y)).ne'
  field_simp

private theorem partial_front (i : I) (is : List I) (a : R) :
    partials (i :: is) a = partials is (chart.d i a) := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    change chart.d i (chart.d j (partials is a)) = chart.d j (partials is (chart.d i a))
    rw [chart.commute]
    exact congrArg (chart.d j) ih

private theorem d_product (i : I) (f g : R) :
    chart.d i (expField f * g) = expField f * (g * chart.d i f + chart.d i g) := by
  rw [Derivation.leibniz,d_exp]
  simp only [smul_eq_mul]
  ring

theorem jet_exp_mul {F G : ℝ → R} {f g : R} (h : JetVariation F f) (k : JetVariation G g) :
    JetVariation (fun s => expField (F s) * G s) (expField (F 0) * (G 0 * f + g)) := by
  intro is
  induction is generalizing G g with
  | nil =>
    have he := (exp_variation h.base).mul k.base
    rw [show expField (F 0) * (G 0 * f + g) =
      expField (F 0) * f * G 0 + expField (F 0) * g by ring]
    exact he
  | cons i is ih =>
    simp only [partial_front,d_product]
    have e := ih ((k.mul (h.d i)).add (k.d i))
    have a : (G 0 * f + g) * chart.d i (F 0) + chart.d i (G 0 * f + g) =
        (G 0 * chart.d i (F 0) + chart.d i (G 0)) * f +
          (g * chart.d i (F 0) + G 0 * chart.d i f + chart.d i g) := by
      simp only [map_add,Derivation.leibniz,smul_eq_mul]
      ring
    rw [a]
    exact e

#print axioms exp_variation
#print axioms jet_exp_mul
end ADM.Quantum.ShapeTime
