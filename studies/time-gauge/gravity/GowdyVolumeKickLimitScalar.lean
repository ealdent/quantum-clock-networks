import GowdyVolumePhaseBase
import GowdyVolumeSites
import GowdyVolumeAccelBase

/-! # Passing a launch derivative to an infinite-size limit

A uniform second derivative bound gives a quadratic remainder. Only
pointwise convergence is then needed for the limit of the first derivative
at zero. -/
noncomputable section
namespace ADM.Gowdy.VolumeKickLimit
open Filter Set VolumeProp VolumeAccel
open VolumePhase (μ)
open VolumeSites (Control CellControl Distant)
open VolumeInfluence (comm)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1100000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3400

/-- A bound on the closed half-line ending at log area one. -/
def Second (f : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ t ≤ 1, DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
    |deriv (deriv f) t| ≤ K

variable {K c : ℝ} {f : ℝ → ℝ}

theorem Second.remainder (hf : Second f K) (hc : HasDerivAt f c 0) {t : ℝ} (ht : t ≤ 1) :
    |f t - f 0 - t*c| ≤ K * |t| * |t| := by
  have hk := (abs_nonneg _).trans (hf 0 zero_le_one).2.2
  have h₁ (r : ℝ) (hr : r ∈ uIcc 0 t) : r ≤ 1 := hr.2.trans (max_le zero_le_one ht)
  have h₂ (r : ℝ) (hr : r ∈ uIcc 0 t) : |deriv f r - c| ≤ K * |t| := by
    have he := (convex_Iic (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (C := K) (fun s hs => (hf s hs).2.1)
      (fun s hs => (Real.norm_eq_abs _).trans_le (hf s hs).2.2)
      (x := 0) (show (0:ℝ) ≤ 1 by norm_num) (y := r) (h₁ r hr)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,hc.deriv] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ hk)
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_left_of_mem_uIcc hr
  let g := fun r : ℝ => f r - r*c
  have hg (r : ℝ) (hr : r ∈ uIcc 0 t) : HasDerivAt g (deriv f r-c) r := by
    simpa only [one_mul] using ((hf _ (h₁ r hr)).1.hasDerivAt.sub
      ((hasDerivAt_id' r).mul_const c))
  have he := (convex_uIcc (0:ℝ) t).norm_image_sub_le_of_norm_deriv_le
    (f := g) (C := K * |t|) (fun r hr => (hg r hr).differentiableAt)
    (fun r hr => by rw [(hg r hr).deriv,Real.norm_eq_abs]; exact h₂ r hr)
    left_mem_uIcc right_mem_uIcc
  simpa only [g,Real.norm_eq_abs,zero_mul,sub_zero,sub_right_comm (f t)] using he

theorem limit_rate {F : ℕ → ℝ → ℝ}
    (hc : ∀ n, HasDerivAt (F n) c 0) (hb : ∀ n, Second (F n) K)
    (hl : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    HasDerivAt f c 0 := by
  have he (t : ℝ) (ht : t ≤ 1) : |f t-f 0-t*c| ≤ K * |t| * |t| :=
    le_of_tendsto (((hl t).sub (hl 0)).sub_const (t*c)).abs
      (Eventually.of_forall fun n => (hb n).remainder (hc n) ht)
  rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun t => K * |t|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [abs_zero,mul_zero] using hi.abs.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iic_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht h1
  have hn : t ≠ 0 := ht
  rw [slope_def_field,sub_zero,Real.norm_eq_abs,div_sub' hn,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hn)).mpr (he t h1)

#print axioms Second
#print axioms Second.remainder
#print axioms limit_rate

end ADM.Gowdy.VolumeKickLimit
