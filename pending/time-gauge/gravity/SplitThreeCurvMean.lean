import SplitThreeCurvWave
import SplitThreeCurvField

/-! # Exact constant and first-mode contractions of the classical symbol -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000


theorem lambda_tendsto : Tendsto lambda atTop (𝓝 1) := by
  have ht : Tendsto mesh atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨mesh_zero,Eventually.of_forall mesh_pos⟩
  have hd := ((Real.hasDerivAt_sin 0).tendsto_slope_zero_right.comp ht).pow 2
  unfold lambda
  simpa only [Function.comp_apply,smul_eq_mul,zero_add,Real.sin_zero,sub_zero,
    Real.cos_zero,one_pow,div_eq_mul_inv,mul_comm] using hd

variable {n : ℕ}

theorem diff_one (n : ℕ) (i : I) : gridDiff n i r1 (sample n 1) = 0 := by
  funext s
  change (2 * r1.h n)⁻¹ * (sample n 1 _ - sample n 1 _) = 0
  simp [sample]

theorem curvature_one (x : Raw n) : mean n (sample n 1 * curvature7 x) = 0 := by
  simp only [curvature_mean,diff_one,map_zero,zero_mul,sub_zero,Finset.sum_const_zero]

def transverse (x : Raw n) : Cell n → ℝ :=
  fields x ((1,1),false) + fields x ((2,2),false)

theorem curvature_cos (x : Raw n) :
    mean n (sample n c * curvature7 x) =
      -lambda n * mean n (sample n c * transverse x) := by
  rw [curvature_mean]
  simp [dd_c,Fin.sum_univ_three,metricGrid_diag,transverse,mul_add,map_add,
    map_smul,smul_eq_mul]
  abel

#print axioms lambda_tendsto
#print axioms diff_one
#print axioms curvature_one
#print axioms transverse
#print axioms curvature_cos
end ADM.Split.Three
