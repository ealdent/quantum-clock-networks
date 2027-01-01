import GowdyVolumeUVFieldMimic

/-! # Overlap bound for finite records reproduced at a different area -/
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

theorem mean_intertwines (a b : ℝ) (N : ℕ) (x : State) :
    mimic a b N (average a N x) = average b N (mimic a b N x) := by
  rw [average,Binary.average,map_smul,map_sum,average,Binary.average]
  apply congrArg (fun z : State => (N:ℂ)⁻¹ • z)
  exact Finset.sum_congr rfl fun i hi => mimic_site a b (Finset.mem_range.mp hi) x

theorem residual_inner (b : ℝ) (N : ℕ) (x y : State) :
    ‖⟪residual b N x,y⟫_ℂ‖ ≤ ‖x‖ * ‖residual b N y‖ := by
  let A := fun i => (observable b i).symm
  have he : ⟪residual b N x,y⟫_ℂ =
      ⟪x,Binary.average A N y - conj (point b) • y⟫_ℂ := by
    simp only [residual,average,Binary.average,A,inner_sub_left,inner_sub_right,
      inner_smul_left,inner_smul_right,map_inv₀,map_natCast,sum_inner,inner_sum,
      LinearIsometryEquiv.inner_map_eq_flip]
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  exact le_of_eq (congrArg (fun t => ‖x‖ * t)
    (Binary.inverse_residual (commute b) N (point b) y))

theorem point_ne (h : a ≠ b) : point a ≠ point b :=
  fun he => h (response_strict.injective (congrArg Complex.re he))

theorem mimic_bound (a b : ℝ) (N : ℕ) (x y : State) :
    ‖point b - point a‖ * ‖⟪mimic a b N x,y⟫_ℂ‖ ≤
    ‖residual a N x‖ * ‖y‖ + ‖x‖ * ‖residual b N y‖ := by
  let J := mimic a b N
  have he : conj (point b - point a) * ⟪J x,y⟫_ℂ =
      ⟪J (residual a N x),y⟫_ℂ - ⟪residual b N (J x),y⟫_ℂ := by
    unfold J residual
    rw [map_sub (mimic a b N),mean_intertwines,map_smul,inner_sub_left,inner_sub_left,
      inner_smul_left,inner_smul_left,map_sub (conj)]
    ring
  rw [← RCLike.norm_conj (point b - point a),← norm_mul,he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [LinearIsometryEquiv.norm_map] using
      norm_inner_le_norm (𝕜 := ℂ) (J (residual a N x)) y
  · simpa only [LinearIsometryEquiv.norm_map] using residual_inner b N (J x) y

#print axioms mean_intertwines
#print axioms residual_inner
#print axioms point_ne
#print axioms mimic_bound

end ADM.Gowdy.VolumeUV.Field
