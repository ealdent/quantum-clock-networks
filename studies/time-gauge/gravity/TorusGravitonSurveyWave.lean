import TorusGravitonSurveyWaveMotion

/-! # A uniform disk radius for two unknown endpoints

Keep the phase sine, phase cosine and reciprocal frequency as separate
bounded variables. The compact box bounds the transfer denominator.
The determinant gap is used only on actual transfer matrices.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey
open Real (exp sin cos)
open Edge (aa bb cc dd angle)
set_option maxHeartbeats 1200000

variable {k : ℝ}

open Set

private abbrev Box := ℝ × ℝ × ℝ × ℝ × ℝ

private def boxDen (z : Box) : ℂ :=
  let x := z.1
  let t := z.2.1
  let u := z.2.2.1
  let S := z.2.2.2.1
  let C := z.2.2.2.2
  let A := exp (x-t) * C + exp x * S * u
  let B := exp (-x-t) * S + (exp (-t) - exp (-x)) * C * u + S * u^2
  let P := -(exp (x+t)) * S
  let D := exp (t-x) * C - exp t * S * u
  ((A:ℂ) + Complex.I * B) - Complex.I * ((P:ℂ) + Complex.I * D)

private theorem box_eq (k x t : ℝ) :
    diskDen k x t = boxDen (x,t,k⁻¹,sin (angle k x t),cos (angle k x t)) := by
  simp only [diskDen,diskQ,diskP,aa,bb,cc,dd,boxDen,div_eq_mul_inv,inv_pow]

theorem disk_den_cap {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ k x t : ℝ, b ≤ |k| → |x| ≤ a → |t| ≤ a → ‖diskDen k x t‖ ≤ D := by
  have hbox : IsCompact (Icc (-a) a ×ˢ Icc (-a) a ×ˢ Icc (-b⁻¹) b⁻¹ ×ˢ
      Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hc : Continuous boxDen := by unfold boxDen; fun_prop
  obtain ⟨C,hC⟩ := hbox.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 2,le_max_right _ _,?_⟩
  intro k x t hk hx ht
  rw [box_eq]
  refine (hC _ ?_).trans (le_max_left _ _)
  refine ⟨abs_le.mp hx,abs_le.mp ht,?_,abs_le.mp (Real.abs_sin_le_one _),
    abs_le.mp (Real.abs_cos_le_one _)⟩
  change -b⁻¹ ≤ k⁻¹ ∧ k⁻¹ ≤ b⁻¹
  rw [← abs_le,abs_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hb hk

theorem disk_margin (hk : k ≠ 0) (x t : ℝ) :
    2 ≤ (1 - ‖disk k x t‖) * ‖diskDen k x t‖^2 := by
  have hd := (norm_pos_iff.mpr (disk_den_ne hk x t)).ne'
  rw [disk_eq,norm_div,sub_mul,one_mul,sq,← mul_assoc,div_mul_cancel₀ _ hd]
  linarith only [disk_gap hk x t,sq_nonneg (‖diskDen k x t‖ - ‖diskNum k x t‖)]

/-- Uniform over both signs of arbitrarily large frequencies. -/
theorem disk_radius {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ k x t : ℝ, b ≤ |k| → |x| ≤ a → |t| ≤ a → ‖disk k x t‖ ≤ r := by
  obtain ⟨D,hD,h⟩ := disk_den_cap hb a
  have hp : 0 < D := by linarith only [hD]
  refine ⟨1 - 2/D^2,sub_nonneg.mpr ?_,sub_lt_self _ (by positivity),?_⟩
  · rw [div_le_one (by positivity : 0 < D^2)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hD 2]
  intro k x t hk hx ht
  have hk' := abs_pos.mp (hb.trans_le hk)
  rw [le_sub_comm,div_le_iff₀ (by positivity : 0 < D^2)]
  exact (disk_margin hk' x t).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (h k x t hk hx ht) 2)
    (sub_nonneg.mpr (disk_inside hk' x t).le))

#print axioms disk_den_cap
#print axioms disk_margin
#print axioms disk_radius

end ADM.Quantum.Osgood.Pair.Survey
