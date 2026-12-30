import GowdySingleTwirl
import GowdySingleCayley

/-! # The same dial realized on the unrestricted product space -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Beam (circumference)

theorem sweep_flip (i : ℕ) (a : Pair) (u : ℝ) (x y : Sector) (θ : ℝ) :
    ⟪sweep i (kick u a) x θ,y⟫_ℂ = ⟪x,sweep i (kick (-u) a) y θ⟫_ℂ := by
  rw [sweep_eq,sweep_eq,←(shift (-(θ/freq i))).inner_map_map,
    ←(shift (-(θ/freq i))).inner_map_map x,←shift_add,neg_add_cancel,shift_zero,
    ←shift_add,neg_add_cancel,shift_zero,LinearIsometryEquiv.inner_map_eq_flip,local_inverse]

theorem twirl_flip (i : ℕ) (a : Pair) (u : ℝ) (x y : Sector) :
    ⟪twirl i (kick u a) x,y⟫_ℂ = ⟪x,twirl i (kick (-u) a) y⟫_ℂ := by
  rw [twirl_apply,twirl_apply,inner_smul_left,inner_smul_right,←Complex.ofReal_inv,Complex.conj_ofReal]
  congr 1
  let L := Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ y).restrictScalars ℝ)
  let M := innerSL ℂ x
  have hl (v : Sector) : ⟪v,y⟫_ℂ = L v := (inner_conj_symm v y).symm
  rw [hl]
  change _ = M (∫ θ in (0:ℝ)..circumference, sweep i (kick (-u) a) y θ)
  rw [←L.intervalIntegral_comp_comm ((sweep_cont i _ x).intervalIntegrable _ _),
    ←M.intervalIntegral_comp_comm ((sweep_cont i _ y).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr (fun θ _ => (hl _).symm.trans (sweep_flip i a u x y θ))

def ambient (i : ℕ) (a : Pair) (u : ℝ) : Dial Sector where
  B := ((1/4 : ℝ) : ℂ) • (twirl i (kick u a) + twirl i (kick (-u) a))
  symm x y := by
    simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,inner_smul_left,
      Complex.conj_ofReal,inner_add_left,twirl_flip,inner_smul_right,inner_add_right,neg_neg,
      add_comm]
  bound := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,norm_smul,
      Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add
      (average_bound i (kick u a) x) (average_bound i (kick (-u) a) x)))
      (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    exact le_of_eq (by ring)

theorem ambient_fixed (i : ℕ) (a : Pair) (u : ℝ) (x : fixed) :
    (ambient i a u).B x.val = ((dial i a u).B x).val := by
  simp only [ambient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    twirl_fixed,dial,meter_apply,Submodule.coe_smul_of_tower,Submodule.coe_add]

theorem ambient_rotation (i : ℕ) (a : Pair) (u : ℝ) (α : ℕ → ℝ) (x : Sector) :
    rotate α ((ambient i a u).B x) = (ambient i a u).B (rotate α x) := by
  simp only [ambient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    map_smul,map_add,twirl_rotation]

theorem ambient_other (i : ℕ) (a : Pair) (u : ℝ) {j : ℕ} (hji : j ≠ i) (W : Op H₂) (x : Sector) :
    site Position₂.h j W ((ambient i a u).B x) =
      (ambient i a u).B (site Position₂.h j W x) := by
  simp only [ambient,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    map_smul,map_add,twirl_other i _ _ hji]

#print axioms ambient_fixed
#print axioms ambient_rotation
#print axioms ambient_other

end ADM.Gowdy.Single
