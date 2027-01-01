import GowdyVolumeUVFieldOverlap

/-! # No single intertwiner between different area labels -/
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

theorem weak_escape (h : a ≠ b) (x y : State) :
    Tendsto (fun N => ⟪mimic a b N x,y⟫_ℂ) atTop (𝓝 0) := by
  have hm := norm_pos_iff.mpr (sub_ne_zero.mpr (point_ne h.symm))
  have hv := (((varying (fun _ => a) x).norm.mul_const ‖y‖).add
    ((varying (fun _ => b) y).norm.const_mul ‖x‖)).div_const ‖point b - point a‖
  simp only [norm_zero,zero_mul,mul_zero,add_zero,zero_div] at hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun N =>
    (le_div_iff₀' hm).mpr (mimic_bound a b N x y)) hv

theorem no_matching_map (h : a ≠ b) (T : State →L[ℂ] State)
    (he : ∀ n x, T (observable a n x) = observable b n (T x)) : T = 0 := by
  ext1 x
  have ht : Tendsto (fun N => T (average a N x)) atTop (𝓝 (point a • T x)) := by
    simpa only [Function.comp_def,map_smul] using (T.continuous.tendsto _).comp (strong a x)
  have hu : Tendsto (fun N => T (average a N x)) atTop (𝓝 (point b • T x)) := by
    convert strong b (T x) using 1
    ext1 n
    simp only [average,Binary.average,map_smul,map_sum,he]
  have hh := sub_eq_zero.mpr (tendsto_nhds_unique ht hu)
  rw [← sub_smul] at hh
  exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (point_ne h))

#print axioms weak_escape
#print axioms no_matching_map

end ADM.Gowdy.VolumeUV.Field
