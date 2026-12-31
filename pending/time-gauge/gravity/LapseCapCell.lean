import LapseBudgetGap
import LapseShellPhysical
import Mathlib.MeasureTheory.Integral.Prod
import LatticeShearBase

/-! # The normalized torus integral as a probability measure -/
noncomputable section
namespace ADM.LapseShell.Cap
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory TorusSpace Torus Budget Quantum
open scoped Real
set_option maxRecDepth 3400

abbrev Cell := ℝ × ℝ × ℝ

def oneD : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))

instance oneD_prob : IsProbabilityMeasure oneD where
  measure_univ := by
    rw [oneD,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
      smul_eq_mul,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
        ENNReal.ofReal_ne_top]

def ν : Measure Cell := oneD.prod (oneD.prod oneD)

instance ν_prob : IsProbabilityMeasure ν := by unfold ν; infer_instance

def loc (x : Cell) : Point := ![x.1,x.2.1,x.2.2]

theorem loc_cont : Continuous loc := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [loc] <;> fun_prop

def sample (p : R) (x : Cell) := eval (loc x) p

theorem sample_cont (p : R) : Continuous (sample p) :=
  (smooth p).continuous.comp loc_cont

theorem oneD_integral (g : ℝ → ℝ) :
    ∫ x, g x ∂oneD = (∫ x in (0:ℝ)..2 * π, g x) / (2 * π) := by
  rw [oneD,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem sample_int (p : R) : Integrable (sample p) ν := by
  obtain ⟨B,h⟩ := LatticeShear.fixed_bound p
  exact (integrable_const B).mono' (sample_cont p).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h (loc x)))

theorem sample_avg (p : R) : (∫ x, sample p x ∂ν) = avg p := by
  have h := sample_int p
  unfold ν at h ⊢
  rw [integral_prod _ h,avg_apply]
  have hi (a : ℝ) :
      Integrable (fun y : ℝ × ℝ => sample p (a,y)) (oneD.prod oneD) := by
    obtain ⟨B,hb⟩ := LatticeShear.fixed_bound p
    exact (integrable_const B).mono'
      ((sample_cont p).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hb _))
  simp_rw [integral_prod _ (hi _),oneD_integral]
  simp only [sample, loc, intervalIntegral.integral_div]
  ring
#print axioms loc_cont
#print axioms sample_cont
#print axioms oneD_integral
#print axioms sample_int
#print axioms sample_avg

end ADM.LapseShell.Cap
