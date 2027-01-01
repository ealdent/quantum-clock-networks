import GowdyVolumeSubtractResidual

/-! # Large residuals occur arbitrarily close to any prescribed inputs

One of two opposite perturbations by the pinned state has a large
residual. Normalization costs at most a factor two. This statement
uses a fixed operator for the two perturbations, with unrestricted
choice of scalar and spectral parameter before testing the state. -/
noncomputable section
namespace ADM.Gowdy.VolumeSubtract
open VolumeRotor VolumeGraph VolumeProp
open scoped InnerProductSpace
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 310000
set_option maxRecDepth 3200

variable {N m : ℕ} [NeZero N] [NeZero m]


theorem nearby {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) {v x : E} (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    {ε : ℝ} (h : 0 < ε) (hh : ε < 1) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖y-x‖ ≤ 2*ε ∧ ε/2 * ‖T v‖ ≤ ‖T y‖ := by
  let u := (ε:ℂ) • v
  have hu : ‖u‖ = ε := by
    unfold u
    rw [norm_smul,hv,mul_one,Complex.norm_real,Real.norm_of_nonneg h.le]
  have hv' : ‖T u‖ = ε * ‖T v‖ := by
    unfold u
    rw [map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg h.le]
  have he : ‖T u‖ ≤ ‖T (x+u)‖ ∨ ‖T u‖ ≤ ‖T (x-u)‖ := by
    have e := norm_sub_le (T (x+u)) (T (x-u))
    rw [map_add,map_sub,show T x + T u - (T x - T u) = (2:ℂ) • T u by
      rw [two_smul]; abel,norm_smul,Complex.norm_ofNat] at e
    rw [map_add,map_sub]
    by_contra! hn
    linarith only [e,hn.1,hn.2]
  obtain ⟨w,hw,hl⟩ : ∃ w : E, ‖w-x‖ = ε ∧ ε * ‖T v‖ ≤ ‖T w‖ := by
    rw [← hv']
    rcases he with e|e
    · exact ⟨x+u,by rw [add_sub_cancel_left,hu],e⟩
    exact ⟨x-u,by rw [sub_right_comm,sub_self,zero_sub,norm_neg,hu],e⟩
  have hu' := norm_sub_norm_le w x
  have hs := norm_sub_norm_le x w
  rw [hw,hx] at hu'
  rw [norm_sub_rev,hw,hx] at hs
  have hw' : w ≠ 0 := norm_pos_iff.mp (by linarith only [hs,hh])
  let y := (‖w‖:ℂ)⁻¹ • w
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hw'
  have ht : (‖w‖:ℂ) • y = w := by
    unfold y
    rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr hw')),one_smul]
  refine ⟨y,hy,?_,?_⟩
  · have hk : y-w = (1-‖w‖:ℝ) • y := by
      rw [sub_smul,one_smul,← Complex.coe_smul,ht]
    have hp : ‖y-w‖ ≤ ε := by
      rw [hk,norm_smul,hy,mul_one,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith only [hu'],hs⟩
    have hb := norm_add_le (y-w) (w-x)
    rw [sub_add_sub_cancel,hw] at hb
    linarith only [hp,hb]
  · rw [← ht,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] at hl
    have hw₂ : ‖w‖ ≤ 2 := by linarith only [hu',hh]
    linarith only [hl,mul_le_mul_of_nonneg_right hw₂ (norm_nonneg (T y))]

theorem residual_nearby {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (L : E →L[ℂ] E) (z : ℂ) (v x : E) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1)
    {ε : ℝ} (h : 0 < ε) (hh : ε < 1) {R k : ℝ} (hk : 0 ≤ k)
    (hR : R ≤ k * ‖L v - z • v‖) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖y-x‖ ≤ 2*ε ∧ ε/2 * R ≤ k * ‖L y - z • y‖ := by
  let T := L - z • (1 : E →L[ℂ] E)
  obtain ⟨y,hy,he,hl⟩ := nearby T hv hx h hh
  simp only [T,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply] at hl
  refine ⟨y,hy,he,?_⟩
  calc
    _ ≤ ε/2 * (k * ‖L v - z • v‖) := mul_le_mul_of_nonneg_left hR (by positivity)
    _ = k * (ε/2 * ‖L v - z • v‖) := mul_left_comm _ _ _
    _ ≤ k * ‖L y - z • y‖ := mul_le_mul_of_nonneg_left hl hk

theorem cut_nearby {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (B : Model E) (v : E) (hv : ‖v‖ = 1) (d : Cut B)
    (k b : ℝ) (z : ℂ) (x : E) (hx : ‖x‖ = 1) {ε : ℝ}
    (h : 0 < ε) (hh : ε < 1) (R : ℝ)
    (hR : R ≤ |k| * ‖full d.model k b v - z • v‖) :
    ∃ y : E, ‖y‖ = 1 ∧ ‖y-x‖ ≤ 2*ε ∧ ε/2 * R ≤ |k| * ‖full d.model k b y - z • y‖ :=
  residual_nearby (full d.model k b) z v x hv hx h hh (abs_nonneg k) hR

variable (δ η hbar : ℝ)
local notation "A" => lattice N m δ η hbar

theorem counterterm_nearby (hm : 5 ≤ m) (d : Cut (physical A))
    {k : ℝ} (hk : k ≠ 0) (b : ℝ) (z : ℂ) {x : fixed A} (hx : ‖x‖ = 1)
    {ε : ℝ} (h : 0 < ε) (hh : ε < 1) :
    ∃ y : fixed A, ‖y‖ = 1 ∧ ‖y-x‖ ≤ 2*ε ∧
      ε/2 * (Real.sqrt (N:ℝ) * rate N δ hbar) ≤ |k| * ‖full d.model k b y - z • y‖ :=
  cut_nearby (physical A) (pinned N m δ η hbar)
    (pinned_norm (N := N) (m := m) δ η hbar) d k b z x hx h hh
    (Real.sqrt (N:ℝ) * rate N δ hbar)
    (counterterm_lower (N := N) (m := m) δ η hbar hm d hk b z)

#print axioms residual_nearby
#print axioms cut_nearby
#print axioms nearby
#print axioms counterterm_nearby

end ADM.Gowdy.VolumeSubtract
