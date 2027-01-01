import GowdyWeylOverlap

/-! # A Gaussian for each real canonical transfer

Both the squeeze width and quadratic phase are determined by the
rows of the real transfer matrix. No entry alone need be nonzero.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

variable (M : Step) (h : M.det = 1)

def width := 1 / (M.a^2+M.b^2)

def shear := (M.a*M.c+M.b*M.d) / (M.a^2+M.b^2)

include h

theorem row_pos : 0 < M.a^2+M.b^2 := by
  by_contra! hn
  have ha : M.a = 0 := by nlinarith [sq_nonneg M.b]
  have hb : M.b = 0 := by nlinarith [sq_nonneg M.a]
  simp [Step.det,ha,hb] at h

theorem width_pos : 0 < width M := one_div_pos.mpr (row_pos M h)

theorem alpha_pos : 0 < ‖M.alpha‖ := by
  have e := M.canonical_relation
  rw [h] at e
  nlinarith [sq_nonneg ‖M.beta‖,norm_nonneg M.alpha]

theorem preserve (q p r s : ℝ) :
    M.top q p * M.bot r s - M.bot q p * M.top r s = q*s-p*r := by
  unfold Step.top Step.bot
  unfold Step.det at h
  linear_combination (q*s-p*r)*h

theorem preserve_inv (q p : ℝ) :
    M.top (M.adj.top q p) (M.adj.bot q p) = q ∧
    M.bot (M.adj.top q p) (M.adj.bot q p) = p := by
  simp only [Step.top,Step.bot,Step.adj]
  unfold Step.det at h
  constructor
  · linear_combination q*h
  · linear_combination p*h

theorem gaussian_metric (q p : ℝ) :
    width M * (M.top q p)^2 + (M.bot q p - shear M * M.top q p)^2 / width M =
    q^2 + p^2 := by
  have hp := row_pos M h
  have he : M.bot q p - shear M * M.top q p =
      (-M.b*q+M.a*p) / (M.a^2+M.b^2) := by
    unfold Step.top Step.bot shear
    unfold Step.det at h
    field_simp
    linear_combination (-M.b*q+M.a*p)*h
  rw [he,width,Step.top]
  field_simp
  ring

theorem gaussian_alpha :
    ((1 + width M)^2 + shear M ^ 2)/4 = width M * ‖M.alpha‖^2 := by
  have hp := row_pos M h
  have he :
      ((M.a^2+M.b^2+1)^2+(M.a*M.c+M.b*M.d)^2) =
      4*(M.a^2+M.b^2) * ‖M.alpha‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Step.alpha]
    unfold Step.det at h
    linear_combination -(M.a*M.d-M.b*M.c+1+2*(M.a^2+M.b^2))*h
  rw [width,shear]
  field_simp
  linear_combination he


def squeezed : H := gaussian (width M) (shear M) (width_pos M h)

theorem squeezed_overlap :
    ‖⟪vacuum,squeezed M h⟫_ℂ‖^2 = 1/‖M.alpha‖ := by
  apply (sq_eq_sq₀ (sq_nonneg _) (one_div_nonneg.mpr (norm_nonneg _))).mp
  rw [squeezed,overlap_fourth,gaussian_alpha M h]
  have hp := width_pos M h
  have ha := alpha_pos M h
  field_simp

theorem squeezed_coefficient (q p : ℝ) :
    ⟪squeezed M h,W (M.top q p) (M.bot q p) (squeezed M h)⟫_ℂ =
    ⟪vacuum,W q p vacuum⟫_ℂ := by
  rw [squeezed,gaussian_coefficient,gaussian_metric M h,vacuum_coefficient]

private theorem overlap_pos : 0 < ‖⟪vacuum,squeezed M h⟫_ℂ‖ := by
  have hs : 0 < ‖⟪vacuum,squeezed M h⟫_ℂ‖^2 := by
    rw [squeezed_overlap]
    exact one_div_pos.mpr (alpha_pos _ h)
  exact lt_of_le_of_ne (norm_nonneg _) (fun e => by rw [← e] at hs; norm_num at hs)

def adjustment : ℂ := (starRingEnd ℂ) ⟪vacuum,squeezed M h⟫_ℂ /
  (‖⟪vacuum,squeezed M h⟫_ℂ‖ : ℂ)

def chosen := adjustment M h • squeezed M h

theorem adjustment_norm : ‖adjustment M h‖ = 1 := by
  have hp := overlap_pos M h
  rw [adjustment,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    RCLike.norm_conj,div_self hp.ne']

theorem chosen_ne : ∀ᵐ x ∂volume, chosen M h x ≠ 0 := by
  have ha : adjustment M h ≠ 0 := norm_ne_zero_iff.mp (by rw [adjustment_norm]; exact one_ne_zero)
  have hs : ∀ᵐ x ∂volume, squeezed M h x ≠ 0 :=
    gaussian_ne (width M) (shear M) (width_pos M h)
  filter_upwards [Lp.coeFn_smul (adjustment M h) (squeezed M h),hs] with x hx hy
  rw [chosen,hx]
  exact mul_ne_zero ha hy

theorem chosen_overlap :
    ⟪vacuum,chosen M h⟫_ℂ = (Real.sqrt (1 / ‖M.alpha‖):ℂ) := by
  have hp := Complex.ofReal_ne_zero.mpr (overlap_pos M h).ne'
  rw [chosen,inner_smul_right,adjustment,div_mul_eq_mul_div,Complex.conj_mul',
    ← squeezed_overlap M h,Real.sqrt_sq (norm_nonneg _)]
  field_simp

theorem chosen_coefficient (q p : ℝ) :
    ⟪chosen M h,W (M.top q p) (M.bot q p) (chosen M h)⟫_ℂ =
    ⟪vacuum,W q p vacuum⟫_ℂ := by
  rw [chosen,map_smul,inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',
    adjustment_norm,Complex.ofReal_one,one_pow,one_mul,squeezed_coefficient]

#print axioms chosen_overlap
#print axioms chosen_coefficient
#print axioms gaussian_metric
#print axioms squeezed_overlap
#print axioms squeezed_coefficient
end ADM.Gowdy.Weyl
