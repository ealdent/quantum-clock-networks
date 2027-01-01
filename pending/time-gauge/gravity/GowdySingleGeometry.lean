import GowdySingleGammaAction
import GowdyBeamJoint

/-! # The normalized mean-metric cost has the classical momentum value -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Operator.Spectrum Renorm

def geometricCost (A : Prescription) (S : Finset ℕ) := principal A S / Back.period
def geometricError (A : Prescription) (S : Finset ℕ) := (fluctBound A S / Back.period)^2

theorem geometric_residual (A : Prescription) (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r)
    {y : fixed} (hy : (prepared S r,y) ∈ A.metricMean.graph) :
    ‖((1/r^2:ℝ):ℂ) • y - (geometricCost A S:ℂ) • prepared S r‖^2 ≤
      geometricError A S / r := by
  have hp := zero_lt_one.trans_le hr
  have ht := positive_period
  have hu : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hv : (Back.period:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have he : ((1/r^2:ℝ):ℂ) • y.val - (geometricCost A S:ℂ) • (prepared S r).val =
      ((1/(r^2 * Back.period):ℝ):ℂ) • (gammaAction A S r -
        (↑(r^2 * principal A S):ℂ) • (prepared S r).val) := by
    rw [←gamma_equal A S hr hy,smul_sub,smul_smul,smul_smul,geometricCost,period_eq]
    congr 2 <;> push_cast <;> field_simp
  rw [←Submodule.norm_coe,Submodule.coe_sub,Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower,he,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (gamma_error A S hr) (by positivity : 0 ≤ 1/(r^2*Back.period))) 2).trans ?_
  rw [geometricError,mul_pow,mul_pow _ (_ * Real.sqrt r),mul_pow r,Real.sq_sqrt hp.le]
  exact le_of_eq (by field_simp)

variable {s a t : ℝ} (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)

theorem geometric_moment (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) :
    let μ := measurement hs ha ht (prepared S r)
    let m := geometricCost (Operator.accumulated hs ha ht) S
    Integrable (fun u : ℝ => ((1/r^2)*u-m)^2) μ ∧
      (∫ u : ℝ, ((1/r^2)*u-m)^2 ∂μ) ≤ geometricError (Operator.accumulated hs ha ht) S / r := by
  have hp := zero_lt_one.trans_le hr
  obtain ⟨y,hy⟩ := LinearPMap.mem_domain_iff.mp (prepared_domain (Operator.accumulated hs ha ht) S r)
  have h := Beam.scaled_moment (measurement_moments hs ha ht hy).2.2
    (by positivity : 0 < 1/r^2) (geometricCost (Operator.accumulated hs ha ht) S)
  exact ⟨h.1,h.2.le.trans (geometric_residual _ _ hr hy)⟩

/-- The limiting coefficient is a sum of *actual classical* propagated
mode energies, one for each launched pure scaled momentum. -/
theorem geometric_classical (S : Finset ℕ) :
    geometricCost (Operator.accumulated hs ha ht) S =
      (∑ i ∈ S, ∫ u in a..t, physicalEnergy
        (UV.launch (freq i) s 0 (1 / Real.sqrt (freq i))) u) / Back.period := by
  rw [geometricCost,principal]
  refine congrArg (· / Back.period) (Finset.sum_congr rfl (fun i _ => ?_))
  simpa only [Operator.accumulated,Form.eval,zero_div,zero_pow (by decide : 2 ≠ 0),one_pow,
    mul_zero,mul_one,zero_mul,zero_add] using integrated_launch (freq_pos i) hs ha ht 0 1

theorem geometric_pos (hat : a < t) {S : Finset ℕ} (hS : S.Nonempty) :
    0 < geometricCost (Operator.accumulated hs ha ht) S := by
  have h := strict hs ha ht hat
  refine div_pos (Finset.sum_pos (fun i _ => ?_) hS) positive_period
  let F := (Operator.accumulated hs ha ht).F i
  have he : 0 < frequency F := h.pos_freq i
  have hm : 0 < F.mean := (h.pos i).1
  have ht : ‖F.pair‖ < F.mean := by
    nlinarith only [(h.pos i).sq,sq_pos_of_pos he,hm,norm_nonneg F.pair]
  change 0 < F.pp
  rw [F.pair_parts.2.2]
  exact sub_pos.mpr ((Complex.re_le_norm F.pair).trans_lt ht)

#print axioms geometric_moment
#print axioms geometric_classical
#print axioms geometric_pos

end ADM.Gowdy.Single
