import SplitRecoveryPulseCurrent

/-! # A lower bound for loss of survival probability -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
variable {β κ : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {B : Wave.Form β κ}
  {s : ℕ → ℝ} {z : ℕ → ℂ} {ψ : ℕ → ℝ → H} {C : ℝ} {e : ℕ → ℝ}

variable {p q r x y v : H} {M m : ℝ}

def loss (v x : H) := 1 - ‖⟪v,x⟫_ℂ‖^2

theorem loss_continuous (v : H) : Continuous (loss v) :=
  continuous_const.sub ((continuous_const.inner (𝕜:=ℂ) continuous_id).norm.pow 2)

theorem loss_formula (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) :
    loss v x = ‖x - ⟪v,x⟫_ℂ • v‖^2 := by
  rw [norm_sub_sq (𝕜:=ℂ),hx,norm_smul,hv,mul_one,inner_smul_right,←inner_conj_symm x v,
    Complex.mul_conj]
  change 1 - ‖⟪v,x⟫_ℂ‖^2 = 1^2 - 2 * Complex.normSq ⟪v,x⟫_ℂ + ‖⟪v,x⟫_ℂ‖^2
  rw [Complex.normSq_eq_norm_sq]
  ring

private theorem overlap (hp : ‖p‖ ≤ M) (hx : ‖x‖ ≤ 1) : ‖⟪p,x⟫_ℂ‖ ≤ M :=
  (norm_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hp)

theorem current_bound (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (hx : ‖x‖ ≤ 1) :
    |current p q x| ≤ M^2 := by
  apply (Complex.abs_im_le_norm _).trans
  rw [norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (overlap hp hx) (overlap hq hx) (norm_nonneg _)
    ((norm_nonneg _).trans hp)

private theorem cross (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖⟪p,y⟫_ℂ * conj ⟪q,y⟫_ℂ - ⟪p,x⟫_ℂ * conj ⟪q,x⟫_ℂ‖ ≤ 2 * M^2 * ‖x-y‖ := by
  have hn := (norm_nonneg _).trans hp
  have hd {a : H} (ha : ‖a‖ ≤ M) : ‖⟪a,x⟫_ℂ - ⟪a,y⟫_ℂ‖ ≤ M * ‖x-y‖ := by
    rw [←inner_sub_right]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have he (a b c d : ℂ) : a * conj b - c * conj d =
      -((c-a) * conj b + c * conj (d-b)) := by rw [map_sub]; ring
  rw [he,norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  refine (add_le_add (mul_le_mul (hd hp) (overlap hq hy) (norm_nonneg _)
    (mul_nonneg hn (norm_nonneg _))) (mul_le_mul (overlap hp hx) (hd hq)
    (norm_nonneg _) hn)).trans_eq ?_
  ring

private theorem rate_lower (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (hr : ‖r‖ ≤ M)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    rate p q r y - rate p q r x ≤ 4 * M^2 * ‖x-y‖ := by
  rw [rate,rate,←Complex.sub_re,sub_sub_sub_comm]
  apply (Complex.re_le_norm _).trans
  apply (norm_sub_le _ _).trans
  exact (add_le_add (cross hp hr hx hy) (cross hq hq hx hy)).trans_eq (by ring)

private theorem rate_smul (p q r x : H) (a : ℂ) :
    rate p q r (a • x) = ‖a‖^2 * rate p q r x := by
  simp only [rate,inner_smul_right,map_mul]
  rw [show a * ⟪p,x⟫_ℂ * (conj a * conj ⟪r,x⟫_ℂ) -
        a * ⟪q,x⟫_ℂ * (conj a * conj ⟪q,x⟫_ℂ) =
      (a * conj a) * (⟪p,x⟫_ℂ * conj ⟪r,x⟫_ℂ - ⟪q,x⟫_ℂ * conj ⟪q,x⟫_ℂ) by ring,
    Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]

/-- A pointwise inequality with no phase choice and no division by the overlap. -/
theorem rate_loss (hp : ‖p‖ ≤ M) (hq : ‖q‖ ≤ M) (hr : ‖r‖ ≤ M)
    (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) (hm : 0 < m) (hv' : m ≤ rate p q r v) :
    m^2 / 2 ≤ m * rate p q r x + (m^2 + 8*M^4) * loss v x := by
  let a := ⟪v,x⟫_ℂ
  have hy : ‖a • v‖ ≤ 1 := by
    rw [norm_smul,hv,mul_one]
    exact overlap hv.le hx.le
  have hd := rate_lower hp hq hr hx.le hy
  rw [rate_smul] at hd
  have he : ‖a‖^2 = 1 - ‖x - a • v‖^2 := by
    rw [←loss_formula hv hx,loss,sub_sub_cancel]
  rw [loss_formula hv hx]
  have h₁ : (1 - ‖x - a • v‖^2)*m - rate p q r x ≤ 4 * M^2 * ‖x - a • v‖ := by
    rw [←he]
    exact (sub_le_sub (mul_le_mul_of_nonneg_left hv' (sq_nonneg ‖a‖)) le_rfl).trans hd
  nlinarith only [mul_le_mul_of_nonneg_left h₁ hm.le,sq_nonneg (m - 4*M^2*‖x-a • v‖)]

#print axioms loss
#print axioms loss_continuous
#print axioms loss_formula
#print axioms current_bound
#print axioms rate_loss
end ADM.SplitWick.Recovery
