import SplitPathMatrix

/-! # The effective lapse classifies paths on any fixed nonzero input -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open SplitWick.Wave.Cube (Frequency)
open SplitADM (Slot normal)
open Moment (CellPoly speed variance)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open SplitLimit


theorem path_distance_sq (p q : List (R × ℝ)) (x : Space) :
    Tendsto (fun j => ‖pathOp p j x - pathOp q j x‖^2) atTop
      (𝓝 (2 * (1 - Real.exp (-variance (effective q - effective p) / 2)) * ‖x‖^2)) := by
  have ht := (Complex.continuous_re.tendsto _).comp (path_overlap p q x x)
  have hh := ((ht.const_mul 2).const_sub (‖x‖^2)).add_const (‖x‖^2)
  rw [Complex.re_ofReal_mul,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _] at hh
  convert hh using 1
  · ext j
    rw [norm_sub_sq (𝕜:=ℂ),path_norm,path_norm]
    rfl
  · congr 1
    ring

theorem path_eq_iff (p q : List (R × ℝ)) {x : Space} (hx : x ≠ 0) :
    Tendsto (fun j => ‖pathOp p j x - pathOp q j x‖) atTop (𝓝 0) ↔
      effective p = effective q := by
  refine ⟨fun ht => ?_,fun he => path_eq_limit he x⟩
  by_contra hn
  have he := tendsto_nhds_unique (path_distance_sq p q x) (ht.pow 2)
  have hv := Moment.variance_pos (sub_ne_zero.mpr (Ne.symm hn))
  have h₁ : 0 < 1 - Real.exp (-variance (effective q - effective p) / 2) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h₂ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [zero_pow (by decide : 2 ≠ 0)] at he
  exact (ne_of_gt (by positivity)) he

/-- Allowing an arbitrary phase at each cutoff does not identify additional paths. -/
theorem path_ray_iff (p q : List (R × ℝ)) {x : Space} (hx : x ≠ 0) :
    (∃ a : ℕ → ℂ, (∀ j, ‖a j‖ = 1) ∧
      Tendsto (fun j => ‖pathOp p j x - a j • pathOp q j x‖) atTop (𝓝 0)) ↔
      effective p = effective q := by
  refine ⟨?_,fun he => ⟨fun _ => 1,fun _ => norm_one,?_⟩⟩
  · rintro ⟨a,ha,ht⟩
    by_contra hn
    have hm := (path_overlap p q x x).norm
    have hs : ‖⟪x,x⟫_ℂ‖ = ‖x‖^2 := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_of_nonneg (norm_nonneg _)]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,hs] at hm
    have he := ((hm.const_mul 2).const_sub (‖x‖^2)).add_const (‖x‖^2)
    have hle := le_of_tendsto_of_tendsto' he (ht.pow 2) (fun j => by
      rw [norm_sub_sq (𝕜:=ℂ),norm_smul,ha,one_mul,path_norm,path_norm,inner_smul_right]
      have hr := Complex.re_le_norm (a j * ⟪pathOp p j x,pathOp q j x⟫_ℂ)
      rw [norm_mul,ha,one_mul] at hr
      exact add_le_add_right (sub_le_sub_left (mul_le_mul_of_nonneg_left hr
        (by norm_num : (0:ℝ) ≤ 2)) _) _)
    have hv := Moment.variance_pos (sub_ne_zero.mpr (Ne.symm hn))
    have h₁ : 0 < 1 - Real.exp (-variance (effective q - effective p) / 2) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    linarith [mul_pos h₁ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))]
  · simpa only [one_smul] using path_eq_limit he x

#print axioms path_distance_sq
#print axioms path_eq_iff
#print axioms path_ray_iff
end ADM.Split.Finite
