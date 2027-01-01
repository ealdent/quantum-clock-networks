import GowdySingleTransport

/-! # Estimating the normalized mean-metric change by the endpoint readout -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Renorm

theorem cost_components (i : ℕ) :
    Continuous (fun z => ((intervalCost z).F i).xx) ∧
    Continuous (fun z => ((intervalCost z).F i).sym) ∧
    Continuous (fun z => ((intervalCost z).F i).pp) := by
  have hx : Continuous (fun z => ((intervalCost z).F i).xx) := by
    simpa only [Form.eval,one_pow,mul_one,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
      using integrated_reading i 1 0
  have hp : Continuous (fun z => ((intervalCost z).F i).pp) := by
    simpa only [Form.eval,one_pow,mul_one,mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
      using integrated_reading i 0 1
  refine ⟨hx,?_,hp⟩
  refine ((((integrated_reading i 1 1).sub hx).sub hp).div_const 2).congr (fun z => ?_)
  unfold Form.eval
  ring

theorem subtraction_cont (i : ℕ) : Continuous (fun z => (intervalCost z).c i) := by
  have hs : Continuous (fun z : Point => z.1.val) := continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun z : Point => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hu := (continuous_const (y:=(1:ℝ))).div hs (fun z => ne_of_gt (show 0 < z.1.val from z.1.property))
  have hv := (continuous_const (y:=(1:ℝ))).div ht (fun z => ne_of_gt (show 0 < z.2.val from z.2.property))
  have he := (((ht.sub hs).mul (continuous_const (y:=freq i))).div_const 2).add
    (((hu.sub hv).div_const 16).div_const (freq i))
  refine he.congr fun z => ?_
  exact (integratedCounter_eq (freq_pos i) z.1.property z.2.property).symm

theorem idealGamma_cont (S : Finset ℕ) : Continuous (idealGamma S) :=
  (continuous_finset_sum S (fun i _ => (cost_components i).2.2)).div_const Back.period

theorem cost_zero (S : Finset ℕ) (z : Point) (h : z.1 = z.2) :
    idealGamma S z = 0 := by
  simp only [idealGamma,geometricCost,principal,intervalCost,Operator.accumulated,
    integrated,Form.integral,h,intervalIntegral.integral_same,Finset.sum_const_zero,zero_div]

theorem normalized_cost (K : Set Point) (S : Finset ℕ) :
    Identifiable K (idealGamma S) := by
  refine ⟨(idealGamma_cont S).continuousOn,?_⟩
  intro z _ w _ he
  rcases he with rfl|⟨a,b⟩
  · rfl
  exact (cost_zero S z a).trans (cost_zero S w b).symm

theorem cost_sign (S : Finset ℕ) (hS : S.Nonempty) (z : Point) :
    (z.1 < z.2 → 0 < idealGamma S z) ∧
    (z.2 < z.1 → idealGamma S z < 0) := by
  refine ⟨fun h => geometric_pos z.1.property z.1.property z.2.property h hS,fun h => ?_⟩
  have he : idealGamma S z = - geometricCost
      (Operator.accumulated z.1.property z.2.property z.1.property) S := by
    rw [idealGamma,intervalCost,geometric_classical,geometric_classical,←neg_div,
      ← Finset.sum_neg_distrib]
    exact congrArg (· / Back.period) (Finset.sum_congr rfl
      (fun _ _ => intervalIntegral.integral_symm _ _))
  exact he.trans_lt (neg_neg_of_pos
    (geometric_pos z.1.property z.2.property z.1.property h hS))

#print axioms idealGamma_cont
#print axioms normalized_cost
#print axioms cost_sign

end ADM.Gowdy.Single
