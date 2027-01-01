import ModularTime.AreaClipGap

/-! Evenness supplies two representations of the same evaluation. Averaging
them halves the leading squared norm when their correlation vanishes. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Leakage
open Real Set MeasureTheory Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem averaging {u v f : H} {b : ℂ} {m e : ℝ}
    (hu : ‖u‖^2 ≤ m) (hv : ‖v‖^2 ≤ m) (hf : ‖f‖ ≤ 1)
    (he : ‖⟪u,v⟫_ℂ‖ ≤ e) (h₁ : ⟪u,f⟫_ℂ=b) (h₂ : ⟪v,f⟫_ℂ=b) :
    ‖b‖^2 ≤ (m+e)/2 := by
  have hn := (norm_inner_le_norm (𝕜 := ℂ) (u+v) f).trans
    (mul_le_of_le_one_right (norm_nonneg _) hf)
  rw [inner_add_left,h₁,h₂,← two_mul,norm_mul,Complex.norm_ofNat] at hn
  have hs := pow_le_pow_left₀ (by positivity) hn 2
  rw [norm_add_sq (𝕜 := ℂ)] at hs
  have hh := (RCLike.re_le_norm _).trans he
  linarith only [hs,hh,hu,hv]

def majorant (s d e : ℝ) : ℝ := (1/(4*π*s)+e)/(2*d)

theorem evaluation {u v f : H} {b z : ℂ} {s e : ℝ}
    (hu : ‖u‖^2=1/(4*π*s)) (hv : ‖v‖^2=1/(4*π*s)) (hf : ‖f‖ ≤ 1)
    (he : ‖⟪u,v⟫_ℂ‖ ≤ e) (h₁ : ⟪u,f⟫_ℂ=z*b) (h₂ : ⟪v,f⟫_ℂ=z*b)
    (hz : z ≠ 0) :
    ‖b‖^2 ≤ majorant s (‖z‖^2) e := by
  have h := averaging hu.le hv.le hf he h₁ h₂
  rw [norm_mul,mul_pow] at h
  unfold majorant
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem majorant_limit {s d e : ℕ → ℝ} {D : ℝ}
    (hd : Tendsto d atTop (𝓝 D)) (hD : 0 < D)
    (hs : Tendsto s atTop (𝓝 1)) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => majorant (s n) (d n) (e n)) atTop
      (𝓝 (1/(8*π*D))) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).div
    (hs.const_mul (4*π)) (by positivity)).add he).div (hd.const_mul 2) (by positivity)
  convert h using 2
  field_simp
  ring

end ModularTime.Gowdy.HistoryReader.Leakage
