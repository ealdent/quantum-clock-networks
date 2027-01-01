import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Characteristic triangles for an unbounded shape coordinate

All endpoints are real. Reversed endpoint order covers the other
direction of evolution. Compactness is local to each triangle.
-/
noncomputable section
namespace ADM.Cone
open MeasureTheory Set Filter
open scoped Interval Topology

abbrev Field := ℝ × ℝ → ℂ

def triangle (F : Field) (p : ℝ × ℝ) : ℂ :=
  ∫ a in p.2..p.1, ∫ b in p.2..a, F (a,b)

theorem interval_cont {X : Type*} [TopologicalSpace X] {F : X × ℝ → ℂ}
    (hf : Continuous F) {l r : X → ℝ} (hl : Continuous l) (hr : Continuous r) :
    Continuous (fun x => ∫ t in l x..r x, F (x,t)) := by
  have d (w : X → ℝ) (hw : Continuous w) :
      Continuous (fun x => ∫ t in (0:ℝ)..w x, F (x,t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun x t => F (x,t)) hf hw
  refine (d r hr |>.sub (d l hl)).congr (fun x => ?_)
  have h : Continuous (fun t => F (x,t)) := hf.comp (continuous_const.prodMk continuous_id)
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (l x)) (h.intervalIntegrable (l x) (r x))).symm

theorem inner_cont {F : Field} (hf : Continuous F) (y : ℝ) :
    Continuous (fun a => ∫ b in y..a, F (a,b)) :=
  interval_cont hf continuous_const continuous_id

theorem triangle_cont {F : Field} (hf : Continuous F) : Continuous (triangle F) := by
  have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => ∫ b in q.1.2..q.2, F (q.2,b)) :=
    interval_cont (F := fun w : ((ℝ × ℝ) × ℝ) × ℝ => F (w.1.2,w.2))
      (hf.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      (continuous_snd.comp continuous_fst) continuous_snd
  exact interval_cont hc continuous_snd continuous_fst

theorem triangle_diag (F : Field) (x : ℝ) : triangle F (x,x) = 0 :=
  intervalIntegral.integral_same

#print axioms interval_cont
#print axioms triangle_cont
#print axioms triangle_diag
end ADM.Cone
