import GowdyVolumeUVFieldMean
import GowdyArealEnergyBase

/-! # Uniformity in the setting and stability under convergent changes of the state -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op Vacuum Space cutoff)
open VolumeUVProduct (Admissible implement implement_tendsto)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
open History (Kin Dynamics)
open MeasureTheory VolumeUVDirect
open VolumeUVCdf (cdf)
open ArealFourier (fourier tensor tensor_norm tensor_ae)

open Set
variable {k a A s : ℝ} {r : ℝ → ℝ}
variable {b L U : ℝ}


open VolumeUVDirect (constLift constLift_ae constLift_mean)
variable {x y : State} {N n : ℕ}

theorem varying (B : ℕ → ℝ) (x : State) :
    Tendsto (fun N => residual (B N) N x) atTop (𝓝 0) := by
  refine VolumeProp.dominated
    (f := fun N k => Product.mean ground (gate (B N)) N (x k) - point (B N) • x k)
    (g := fun _ => 0) (fun N => residual_ae (B N) N x)
    (Lp.coeFn_zero Radiation 2 (volume : Measure ℝ)) ?_
    ((ArealEnergy.integrable_norm_sq x).const_mul (2^2)) ?_
  · refine ae_of_all _ fun k => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero,← dist_eq_norm]
    exact Product.mean_varying ground (fun N => gate (B N)) (x k)
  · refine Eventually.of_forall fun N => ae_of_all _ fun k => ?_
    rw [sub_zero,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,two_mul]
    exact add_le_add (Product.mean_le _ _ _ _)
      (mul_le_of_le_one_left (norm_nonneg _) (norm_point _))

theorem residual_le (b : ℝ) (N : ℕ) (x : State) :
    ‖residual b N x‖ ≤ 2*‖x‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,two_mul]
  exact add_le_add (mean_norm_le (observable b) x N)
    (mul_le_of_le_one_left (norm_nonneg _) (norm_point b))

theorem residual_dist (b : ℝ) (N : ℕ) (x y : State) :
    dist (residual b N x) (residual b N y) ≤ 2*dist x y := by
  have he : residual b N x - residual b N y = residual b N (x-y) := by
    simp only [residual,average,Binary.average,map_sub,Finset.sum_sub_distrib,smul_sub]
    abel
  rw [dist_eq_norm,dist_eq_norm,he]
  exact residual_le _ _ _

theorem varying_input (B : ℕ → ℝ) {X : ℕ → State} (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun N => residual (B N) N (X N)) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun N => (dist_triangle _ (residual (B N) N x) 0).trans
      (add_le_add (residual_dist (B N) N (X N) x) le_rfl)) ?_
  simpa using (((tendsto_iff_dist_tendsto_zero.mp hX).const_mul (2:ℝ)).add
    (tendsto_iff_dist_tendsto_zero.mp (varying B x)))

#print axioms varying
#print axioms residual_le
#print axioms residual_dist
#print axioms varying_input

end ADM.Gowdy.VolumeUV.Field
