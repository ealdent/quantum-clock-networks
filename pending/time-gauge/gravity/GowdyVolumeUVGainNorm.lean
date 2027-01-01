import GowdyVolumeUVGainBase

/-! # A strict threshold gain survives normalization

An input of norm at most one which strictly increases a threshold
mass is nonzero. Restoring unit norm can only increase that gain.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUVGain
open History MeasureTheory Filter VolumeFlow VolumeUVZeno
open ArealFourier (fourier tensor tensor_ae tensor_norm)
open VolumeUVCdf (cdf)
open scoped InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → ℝ → Product.Op (Kin E)} {Ω : E}
variable {m n : ℕ} {f : Weyl.H} {x : Kin E} {S : Set ℝ} {c v : ℝ}
variable [CompleteSpace E]

theorem cdf_smul (z : ℂ) (x : Kin E) (c : ℝ) : cdf (z • x) c = ‖z‖^2 * cdf x c := by
  rw [cdf, map_smul, map_smul, norm_smul, mul_pow, cdf]

theorem normalize_gain (V : Product.Op (Kin E))
    (hx : ‖x‖ ≤ 1) (hp : P Ω x = x) (hs : ∀ᵐ k : ℝ, k ∉ S → x k = 0)
    (hv : 0 ≤ v) (h : cdf x c + v < cdf (V x) c) :
    ∃ y : Kin E, ‖y‖ = 1 ∧ P Ω y = y ∧ (∀ᵐ k : ℝ, k ∉ S → y k = 0) ∧
      cdf y c + v < cdf (V y) c := by
  have hn : 0 < ‖x‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, map_zero] at h
    exact h.not_ge (le_add_of_nonneg_right hv)
  let z := (‖x‖:ℂ)⁻¹
  have hz : ‖z‖ = ‖x‖⁻¹ := by
    unfold z
    rw [norm_inv, Complex.norm_of_nonneg hn.le]
  have h₁ : 1 ≤ ‖z‖^2 := by
    rw [hz]
    exact one_le_pow₀ ((one_le_inv₀ hn).mpr hx)
  refine ⟨z • x, by rw [norm_smul, hz, inv_mul_cancel₀ hn.ne'],
    by rw [map_smul, hp], ?_, ?_⟩
  · filter_upwards [hs, Lp.coeFn_smul z x] with k hk he
    intro hi
    rw [he, Pi.smul_apply, hk hi, smul_zero]
  rw [map_smul, cdf_smul, cdf_smul]
  have hh := mul_lt_mul_of_pos_left h (zero_lt_one.trans_le h₁)
  rw [mul_add] at hh
  exact lt_of_le_of_lt (add_le_add le_rfl (le_mul_of_one_le_left hv h₁)) hh

theorem cdf_P_le (hΩ : ‖Ω‖ = 1) (x : Kin E) (c : ℝ) :
    cdf (P Ω x) c ≤ cdf x c :=
  pow_le_pow_left₀ (norm_nonneg _) (P_event hΩ measurableSet_Iic x) 2

#print axioms cdf_smul
#print axioms normalize_gain
#print axioms cdf_P_le

end ADM.Gowdy.VolumeUVGain
