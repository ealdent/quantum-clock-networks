import SliceAccuracyBase

/-! # A mixed operator estimate from compressed probabilities -/
noncomputable section
namespace ADM.Slice.Accuracy.Device
open Pair
open scoped InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] (D : Device ι) {δ : ℝ}

/-- Polarization needs only the upper bounds at unit vectors.
Both outer outcomes may be the same. -/
theorem mixed_of_unit (hd : 0 ≤ δ) (i k j : ι)
    (hi : ∀ y, ‖y‖ = 1 → (⟪y,(D.effect i * D.effect k * D.effect i) y⟫_ℂ).re ≤ δ)
    (hj : ∀ x, ‖x‖ = 1 → (⟪x,(D.effect j * D.effect k * D.effect j) x⟫_ℂ).re ≤ δ) :
    ‖D.effect i * D.effect k * D.effect j‖ ≤ δ := by
  have h (x y : D.H) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      (⟪y,(D.effect i * D.effect k * D.effect j) x⟫_ℂ).re ≤ δ := by
    have sym (m : ι) (u v : D.H) : ⟪D.effect m u,v⟫_ℂ = ⟪u,D.effect m v⟫_ℂ :=
      (D.self m).isSymmetric _ _
    have hp := D.pos k (D.effect i y - D.effect j x)
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,Complex.sub_re,
      Complex.sub_re,Complex.sub_re] at hp
    have hs : (⟪D.effect j x,D.effect k (D.effect i y)⟫_ℂ).re =
        (⟪D.effect i y,D.effect k (D.effect j x)⟫_ℂ).re := by
      rw [← sym k,← inner_conj_symm,Complex.conj_re]
    rw [hs] at hp
    have h₁ := hi y hy
    have h₂ := hj x hx
    simp only [ContinuousLinearMap.mul_apply] at h₁ h₂ ⊢
    rw [← sym i] at h₁ ⊢
    rw [← sym j] at h₂
    linarith only [h₁,h₂,hp]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
  intro x hx
  let z := (D.effect i * D.effect k * D.effect j) x
  change ‖z‖ ≤ δ
  by_cases hz : z = 0
  · rwa [hz,norm_zero]
  have hn := norm_pos_iff.mpr hz
  have hu : ‖((‖z‖⁻¹ : ℝ) : ℂ) • z‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hh := h x _ hx hu
  change (⟪((‖z‖⁻¹ : ℝ) : ℂ) • z,z⟫_ℂ).re ≤ δ at hh
  have he : (⟪z,z⟫_ℂ).re = ‖z‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) z
  rwa [inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,he,pow_two,
    ← mul_assoc,inv_mul_cancel₀ hn.ne',one_mul] at hh

theorem compressed_norm (hd : 0 ≤ δ) (i j : ι)
    (h : ∀ x, (⟪x,(D.effect i * D.effect j * D.effect i) x⟫_ℂ).re ≤ δ * ‖x‖^2) :
    ‖D.effect i * D.effect j * D.effect i‖ ≤ δ := by
  have hh (x : D.H) (hx : ‖x‖ = 1) :
      (⟪x,(D.effect i * D.effect j * D.effect i) x⟫_ℂ).re ≤ δ := by
    simpa only [hx,one_pow,mul_one] using h x
  exact D.mixed_of_unit hd i j i hh hh

/-- A common bound for the two positive compressions controls the mixed product. -/
theorem mixed_le (hd : 0 ≤ δ) (i k j : ι)
    (hi : ‖D.effect i * D.effect k * D.effect i‖ ≤ δ)
    (hj : ‖D.effect j * D.effect k * D.effect j‖ ≤ δ) :
    ‖D.effect i * D.effect k * D.effect j‖ ≤ δ := by
  have h (B : Op D.H) (hb : ‖B‖ ≤ δ) (x : D.H) (hx : ‖x‖ = 1) :
      (⟪x,B x⟫_ℂ).re ≤ δ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hx,one_mul]
    simpa only [hx,mul_one] using (B.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg x))
  exact D.mixed_of_unit hd i k j (h _ hi) (h _ hj)

#print axioms mixed_of_unit
#print axioms compressed_norm
#print axioms mixed_le
end ADM.Slice.Accuracy.Device
