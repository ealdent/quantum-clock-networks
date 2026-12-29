import QuantumProjection

/-! # Achievability for pure states with equal prior probabilities -/
noncomputable section
namespace ADM.Binary
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x y : E} {d t : ℝ}

theorem self_eq (hx : ‖x‖ = 1) : ⟪x,x⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K,hx]; norm_num

theorem probability_gap (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : ⟪x,y⟫_ℂ = (d:ℂ)) (ht : 0 < t) (he : t^2 = 1-d^2) :
    let w := blend (1+t) (-d) x y
    prob (project w) x - prob (project w) y = t := by
  intro w
  have hd' : ⟪y,x⟫_ℂ = (d:ℂ) := by rw [← inner_conj_symm y x,hd,Complex.conj_ofReal]
  have ha : ⟪w,x⟫_ℂ = ((1+t-d^2:ℝ):ℂ) := by
    dsimp only [w]
    rw [blend,inner_add_left,inner_smul_left,inner_smul_left,
      Complex.conj_ofReal,Complex.conj_ofReal,self_eq hx,hd']
    push_cast; ring
  have hb : ⟪w,y⟫_ℂ = ((d*t:ℝ):ℂ) := by
    dsimp only [w]
    rw [blend,inner_add_left,inner_smul_left,inner_smul_left,Complex.conj_ofReal,
      Complex.conj_ofReal,self_eq hy,hd]
    push_cast; ring
  have hw : ‖w‖^2 = 2*t^2*(1+t) := by
    dsimp only [w]
    rw [blend_norm hx hy,hd,Complex.ofReal_re]
    linear_combination (-1-2*t)*he
  rw [project_prob,project_prob,ha,hb,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,hw,← sub_div,div_eq_iff (by positivity)]
  rw [mul_pow,show d^2 = 1-t^2 by linarith]
  ring

theorem optimal (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∃ A : E →ₗ[ℂ] E, Effect A ∧ Preserves x y A ∧ (∀ v, A (A v) = A v) ∧
      risk A x y = (1-Real.sqrt (1-‖⟪x,y⟫_ℂ‖^2))/2 := by
  let d := ‖⟪x,y⟫_ℂ‖
  have hh := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hx,hy,one_mul] at hh
  rcases lt_or_eq_of_le hh with h|h
  · obtain ⟨a,ha,he⟩ := align x y
    let t := Real.sqrt (1-d^2)
    have hp : 0 < 1-d^2 := by unfold d; nlinarith [norm_nonneg ⟪x,y⟫_ℂ]
    have ht : 0 < t := Real.sqrt_pos.mpr hp
    have hy' : ‖a • y‖ = 1 := by rw [norm_smul,ha,hy,one_mul]
    have hg := probability_gap hx hy' he ht (Real.sq_sqrt hp.le)
    dsimp only at hg
    rw [phase_prob _ ha] at hg
    refine ⟨project (blend (1+t) (-d) x (a • y)),projection _,
      project_preserves _ _ _,project_sq _,?_⟩
    change (1 - _ + _)/2 = (1-t)/2
    linarith
  · exact ⟨0,fun v => by simp [prob],fun _ _ _ _ => by simp,fun _ => by simp,
      by simp [risk,prob,h]⟩

#print axioms probability_gap
#print axioms optimal
end ADM.Binary
