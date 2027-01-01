import GowdyVolumeUVHigh

/-! # Finite-time comparison for a single pair excitation

The scalar dressing cancels when comparing the two orders of the
site swap and the local evolution. The endpoint phases in the full
evolution likewise cancel in the norm. Only levels zero and one enter.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter MeasureTheory VolumeUVDirect
open Product (Op)
open Weyl (phase phase_norm)
open VolumeUVCdf (cdf cdf_difference)
open ArealFourier (tensor tensor_norm tensor_ae)
open ArealFree (lift)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200

variable {U : ℝ → ℝ → Op State} {L : ℝ → ℝ → ℂ} {f : Weyl.H}

theorem tower_swap (k a b D : ℝ) (n : ℕ) (hD : 0 ≤ D)
    (he : ∀ j : ℕ, j ≤ 1 → ‖localOp (omega k n) a b (ket j) - ket j‖ ≤ D) :
    ‖tower k a b (excite n Ω) - excite n (tower k a b Ω)‖ ≤ 2*D := by
  have h := excite_error k a b n 1
  rw [one_smul,one_smul] at h
  rw [h]
  by_cases hk : k = 0
  · rw [hk,dressed_zero,dressed_zero,R_zero,sub_self,norm_zero]
    positivity
  simp only [dressed,phased_apply,bare_apply hk,map_smul,← smul_sub,
    norm_smul,phase_norm,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ket 1) _).trans ?_
  rw [two_mul]
  refine add_le_add (he 1 le_rfl) ?_
  rw [← R_zero,← map_sub,LinearIsometryEquiv.norm_map,norm_sub_rev]
  exact he 0 (by decide)

theorem Realizes.swap_norm (hr : Realizes U L) (f : Weyl.H) (a b D : ℝ) (n : ℕ)
    (hD : 0 ≤ D) (he : ∀ᵐ k : ℝ, f k ≠ 0 → ∀ j : ℕ, j ≤ 1 →
      ‖localOp (omega k n) a b (ket j) - ket j‖ ≤ D) :
    ‖U a b (tensor f (excite n Ω)) - lift (excite n) (U a b (tensor f Ω))‖ ≤ 2*D*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (U a b (tensor f (excite n Ω)))
      (lift (excite n) (U a b (tensor f Ω))),
    hr.action a b (tensor f (excite n Ω)), hr.action a b (tensor f Ω),
    ArealFree.lift_ae (excite n) (U a b (tensor f Ω)),
    tensor_ae f (excite n Ω),tensor_ae f Ω,hr.unit_pair a b,he]
    with k hs h₁ h₂ hl h₃ h₄ hu hk
  rw [hs,Pi.sub_apply,h₁,hl,h₂,h₃,h₄]
  simp only [map_smul,← smul_sub,norm_smul,hu,one_mul]
  by_cases hf : f k = 0
  · rw [hf,norm_zero,zero_mul,mul_zero]
  rw [mul_comm ‖f k‖]
  exact mul_le_mul_of_nonneg_right (tower_swap k a b D n hD (hk hf)) (norm_nonneg _)

theorem Realizes.swap_cdf (hr : Realizes U L) (hf : ‖f‖ = 1) (a b D : ℝ) (n : ℕ)
    (hD : 0 ≤ D) (he : ∀ᵐ k : ℝ, f k ≠ 0 → ∀ j : ℕ, j ≤ 1 →
      ‖localOp (omega k n) a b (ket j) - ket j‖ ≤ D) (c : ℝ) :
    |cdf (U a b (tensor f (excite n Ω))) c - cdf (U a b (tensor f Ω)) c| ≤ 4*D := by
  have h := cdf_difference (U a b (tensor f (excite n Ω)))
    (lift (excite n) (U a b (tensor f Ω))) c
  rw [cdf_lift] at h
  refine h.trans ?_
  simp only [LinearIsometryEquiv.norm_map,tensor_norm,hf,vacuum_unit,one_mul]
  have hn := hr.swap_norm f a b D n hD he
  rw [hf,mul_one] at hn
  linarith only [hn]

#print axioms tower_swap
#print axioms Realizes.swap_norm
#print axioms Realizes.swap_cdf

end ADM.Gowdy.VolumeUV
