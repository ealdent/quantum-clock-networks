import SplitArealBase

/-! # Match the ADM normal deformation to the actual areal metric rate -/
noncomputable section
namespace ADM.Split.Areal
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open scoped ContDiff
open SplitADM Repeat
open AxialData (Longitudinal)
open Gowdy (Field)
variable {p t : ℝ} {a : R}

def seed (p : ℝ) (a : R) (t : ℝ) := AxialData.smooth p a 0 t

theorem flat_velocity (P : Tensor R) (i j : I) :
    qdot delta P 1 i j = 2 * P i j - diag P * delta i j := by
  have hd : det (delta : Tensor R) = 1 := by simp +decide [det,delta]
  have hh : (2:R) * half R = 1 := by
    rw [half,←map_ofNat (algebraMap ℝ R) 2,←map_mul,show (2:ℝ)*(1/2)=1 by norm_num,map_one]
  rw [qdot,hd,delta_both,pair_delta]
  simp only [one_pow,mul_one,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [mul_sub, ←mul_assoc, ←mul_assoc, hh, one_mul]

theorem canonical_momentum (p t : ℝ) (a : R) (x : Point) (i j : I) :
    eval x (momentum (seed p a t) i j) =
    t * AxialData.tensor p (AxialData.solve p (eval x a) 0) (eval x a) 0 i j := by
  rw [seed,AxialData.momentum_smooth,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,map_mul,
    AxialData.eval_tensor,AxialData.eval_smoothTrace,map_zero]
  rfl

/-- The actual normal generator, in the unit-lapse convention at the identity metric. -/
theorem match_velocity (hp : p ≠ 0) (ha : Longitudinal a) (t : ℝ) (x : Point) (i j : I) :
    eval x (SplitADM.slope (normal 1) (seed p a t) true i j) =
      Gowdy.AxialSlice.velocity (orient p t) (scale p t) (profile p a (x 0)) i j := by
  have hq : metric (seed p a t) = delta := AxialData.metric_smooth _ _ _ _
  rw [normal_velocity,hq,flat_velocity,map_sub,map_mul,map_ofNat,map_mul,profile_eval ha]
  simp only [diag,map_add,Fin.sum_univ_three,canonical_momentum,
    Gowdy.AxialSlice.velocity,signed_scale]
  fin_cases i <;> fin_cases j <;>
    simp +decide [AxialData.tensor,AxialData.solve,half,delta,Gowdy.AxialSlice.rate] <;>
    field_simp <;> ring

#print axioms flat_velocity
#print axioms canonical_momentum
#print axioms match_velocity

end ADM.Split.Areal
