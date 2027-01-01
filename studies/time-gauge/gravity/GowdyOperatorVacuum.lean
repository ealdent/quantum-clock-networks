import GowdyOperatorInstant
import GowdyOperatorFixed
import GowdyOperatorVector

/-!
# Exact physical vacuum action of the accumulated mean
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq)

def changeVector (s a t : ℝ) : fixed :=
  (2 * (meanChange s a t:ℂ)) • Physical.vacuum + (2:ℂ) • pairEmbedding (pairVector s a t)

def changeTerm (s a t : ℝ) (i : ℕ) :=
  vacuumTerm (integrated (freq i) s a t) (integratedCounter (freq i) a t) i

variable {s a b t : ℝ}

theorem change_sum (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    HasSum (changeTerm s a t) (changeVector s a t) := by
  have hm : HasSum (fun i => ((integrated (freq i) s a t).mean -
      integratedCounter (freq i) a t)) (meanChange s a t) :=
    (integrated_mean_summable hs ha ht).of_abs.hasSum
  have hm' := ((hm.mapL Complex.ofRealCLM).mul_left 2).smul_const Physical.vacuum
  have hp := (pairEmbedding_sum (pairVector s a t)).const_smul (2:ℂ)
  simpa only [changeTerm,vacuumTerm,changeVector,Complex.ofRealCLM_apply,smul_smul,
    pairVector_apply hs ha ht] using hm'.add hp

theorem change_limit (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, changeTerm s a t i) atTop
      (𝓝 (changeVector s a t)) := (change_sum hs ha ht).tendsto_sum_nat

theorem accumulated_onVacuum (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    (accumulated hs ha ht).onVacuum = changeVector s a t := by
  apply Subtype.ext
  have h := (change_sum hs ha ht).mapL fixed.subtypeL
  change HasSum (fun i => (changeTerm s a t i).val) (changeVector s a t).val at h
  simp only [changeTerm,vacuumTerm_val] at h
  exact ((accumulated hs ha ht).term_sum rest).hasSum.unique h

theorem accumulated_action (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    (accumulated hs ha ht).physical ⟨Physical.vacuum,(accumulated hs ha ht).vacuum_mem⟩ =
      changeVector s a t := by
  rw [Prescription.vacuum_action,accumulated_onVacuum]

theorem change_mean (s a t : ℝ) :
    ⟪Physical.vacuum,changeVector s a t⟫_ℂ = 2 * (meanChange s a t:ℂ) := by
  rw [changeVector,inner_add_right,inner_smul_right,inner_smul_right,
    pairEmbedding_orthogonal,inner_self_eq_norm_sq_to_K,vacuum_unit]
  simp

theorem change_amplitude (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) (i : ℕ) :
    ⟪physicalPair i,changeVector s a t⟫_ℂ = 2 * (integrated (freq i) s a t).pair := by
  rw [changeVector,inner_add_right,inner_smul_right,inner_smul_right,
    pair_orthogonal',pairEmbedding_component,pairVector_apply hs ha ht,mul_zero,zero_add]

theorem change_variance (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ‖changeVector s a t - ⟪Physical.vacuum,changeVector s a t⟫_ℂ • Physical.vacuum‖^2 =
      4 * pairPower s a t := by
  rw [change_mean,changeVector,add_sub_cancel_left,norm_smul,Complex.norm_ofNat,
    LinearIsometry.norm_map,mul_pow,pairVector_norm hs ha ht]
  ring

theorem change_norm (hs : 0 < s) (ha : 0 < a) (ht : 0 < t) :
    ‖changeVector s a t‖^2 = 4 * ((meanChange s a t)^2 + pairPower s a t) := by
  rw [changeVector,pythagoras,norm_smul,norm_smul,vacuum_unit,norm_mul,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,LinearIsometry.norm_map,mul_one,mul_pow,mul_pow,
    sq_abs,pairVector_norm hs ha ht]
  · ring
  · rw [inner_smul_left,inner_smul_right,pairEmbedding_orthogonal,mul_zero,mul_zero]

theorem change_add (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    changeVector s a b + changeVector s b t = changeVector s a t := by
  rw [changeVector,changeVector,changeVector,←meanChange_add hs ha hb ht,
    ←pairVector_add hs ha hb ht,map_add,Complex.ofReal_add]
  module

#print axioms change_sum
#print axioms change_limit
#print axioms accumulated_onVacuum
#print axioms accumulated_action
#print axioms change_mean
#print axioms change_amplitude
#print axioms change_variance
#print axioms change_norm
#print axioms change_add
end ADM.Gowdy.Operator
