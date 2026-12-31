import ModularTime.AreaMeterBound
import ModularTime.AreaFluctuation

/-! Discarded systems may be aligned by an unobserved isometry.
For coherent access, compare overlap changes before measuring the
meter. All inner products below are in the underlying real space. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Real Finset
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem alignment (U W : H →ₗ[ℝ] H) (x y : H) (he : W y = x)
    {a b c r t : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hw : ∀ z, ‖W z-z‖ ≤ a*r*‖z‖)
    (hy : ‖U y-y‖ ≤ b*t)
    (hg : ‖U (y-x)-(y-x)‖ ≤ c*r*t) :
    ‖W (U y)-U x‖ ≤ (a*b+c)*r*t := by
  have id : W (U y)-U x = (W (U y-y)-(U y-y)) + (U (y-x)-(y-x)) := by
    rw [map_sub,map_sub,he]
    abel
  rw [id]
  apply le_trans (norm_add_le _ _)
  exact (add_le_add ((hw _).trans (mul_le_mul_of_nonneg_left hy
    (mul_nonneg ha hr))) hg).trans_eq (by ring)

theorem local_change (U V : H →ₗ[ℝ] H) (x y : H)
    (hv : ∀ x y, ⟪V x,V y⟫_ℝ = ⟪x,y⟫_ℝ) (hn : ‖V y‖ = ‖y‖)
    {g t : ℝ} (hd : ‖U x - V x‖ ≤ g*t) :
    |2*(⟪x,y⟫_ℝ - ⟪U x,V y⟫_ℝ)| ≤ 2*g*t*‖y‖ := by
  have h := (abs_real_inner_le_norm (U x-V x) (V y)).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [inner_sub_left,hv,hn,abs_sub_comm] at h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [h]

theorem fresh_loss {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    1 - ⟪x,y⟫_ℝ^2 ≤ ‖x-y‖^2 := by
  rw [norm_sub_sq_real,hx,hy]
  linarith only [sq_nonneg (1 - ⟪x,y⟫_ℝ)]

/-- Finite control spectra. The two incoming amplitudes need not agree.
The charged exposure involves only the left input. -/
theorem spectral {ι : Type*} [Fintype ι] {u v c f : ι → ℝ} {g j : ℝ}
    (hj : 0 < j) (hf : ∀ i, |f i| ≤ g*|c i|) :
    (∑ i, u i*v i*f i)^2 * j ≤
      (∑ i, j*(c i*u i)^2) * (∑ i, v i^2) * g^2 := by
  apply sectors hj (fun i => mul_nonneg hj.le (sq_nonneg _)) (fun i => sq_nonneg _)
  intro i
  have h := pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  rw [sq_abs,mul_pow,sq_abs] at h
  linarith only [mul_le_mul_of_nonneg_left h
    (show 0 ≤ j*(u i*v i)^2 by positivity)]

end ModularTime.Gowdy.Design.Charge
