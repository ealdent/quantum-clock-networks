import GowdyBeamSignal

/-! # A binary positive effect on the translation-fixed Hilbert space -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


def branch (B : Op Sector) : fixed →L[ℂ] Sector :=
  (1/2:ℂ) • (fixed.subtypeL - B.toContinuousLinearEquiv.toContinuousLinearMap.comp fixed.subtypeL)

def effect (B : Op Sector) : fixed →L[ℂ] fixed :=
  (branch B).adjoint.comp (branch B)

def click (B : Op Sector) (x : fixed) := ‖branch B x‖^2

theorem effect_inner (B : Op Sector) (x y : fixed) :
    ⟪x,effect B y⟫_ℂ = ⟪branch B x,branch B y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (branch B) x _

theorem effect_symm (B : Op Sector) (x y : fixed) :
    ⟪x,effect B y⟫_ℂ = ⟪effect B x,y⟫_ℂ := by
  rw [effect_inner,←inner_conj_symm (effect B x) y,effect_inner,inner_conj_symm]

theorem effect_click (B : Op Sector) (x : fixed) :
    ⟪x,effect B x⟫_ℂ = (click B x:ℂ) := by
  rw [effect_inner,inner_self_eq_norm_sq_to_K,click,Complex.ofReal_pow]
  rfl

theorem click_formula (B : Op Sector) (x : fixed) :
    click B x = (‖x‖^2 - (signal B x).re)/2 := by
  change ‖(1/2:ℂ) • (x.val - B x.val)‖^2 = _
  rw [norm_smul,mul_pow,norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map]
  rw [show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  change (1/2:ℝ)^2 * (‖x‖^2 - 2*(signal B x).re + ‖x‖^2) = _
  ring

theorem effect_bounds (B : Op Sector) (x : fixed) :
    0 ≤ click B x ∧ click B x ≤ ‖x‖^2 := by
  refine ⟨sq_nonneg _,?_⟩
  have he : |(signal B x).re| ≤ ‖x‖^2 := (Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm x.val (B x.val)).trans (by rw [B.norm_map,sq]; exact le_rfl))
  rw [click_formula]
  linarith [(abs_le.mp he).1]

theorem click_estimate {n : ℕ} {r : ℝ} {t : Time} (B : Op Sector)
    (χ : ℝ → ℝ) (hc : Continuous χ) {b : ℝ}
    (he : ∀ θ, ‖B (orbit n r t θ) - phase (χ θ) • orbit n r t θ‖ ≤ b) :
    weight n r * |2*click B (flying n r t) - averageR (fun θ => gap (χ θ))| ≤ b*circumference := by
  have h := signal_estimate B (fun θ => phase (χ θ)) (by unfold phase; fun_prop) he
  have hm := (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _)
    (show 0 ≤ weight n r from norm_nonneg _)).trans h
  rw [Complex.sub_re,real_mean χ hc] at hm
  have hg : averageR (fun θ => gap (χ θ)) = 1 - averageR (fun θ => Real.cos (χ θ)) := by
    unfold averageR gap
    rw [intervalIntegral.integral_sub (f:=fun _ => 1) (g:=fun θ => Real.cos (χ θ)) (continuous_const.intervalIntegrable _ _)
      ((Real.continuous_cos.comp hc).intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one,sub_div,
      div_self circumference_pos.ne']
  rw [hg,click_formula,flying_unit,one_pow,show ∀ p q : ℝ,
    2*((1-p)/2)-(1-q) = -(p-q) by intros;ring,abs_neg]
  exact hm

#print axioms effect_bounds
#print axioms effect_click
#print axioms click_estimate

end ADM.Gowdy.Beam
