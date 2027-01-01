import ModularTime.AreaLocalOnset

/-! Two admissible perturbations of the corresponding vacuum vectors.
They need not be orthogonal to each other. We keep track of the cost
of normalization uniformly in the gap of the projected band. -/
noncomputable section
namespace ModularTime.Gowdy.LocalClock
open Real
open scoped InnerProductSpace
set_option maxHeartbeats 1050000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {p q a b c g M r s : ℝ} {x y u v : H}

def perturb (x u : H) (a : ℝ) := x+a • u

theorem perturb_norm (hx : ‖x‖ = 1) (hu : ⟪x,u⟫_ℝ = 0) (a : ℝ) :
    ‖perturb x u a‖^2 = 1+a^2*‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq (perturb x u a)]
  simp only [perturb,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [hu,real_inner_comm x u,hu,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hx]
  ring

theorem perturb_floor (hx : ‖x‖ = 1) (hu : ⟪x,u⟫_ℝ = 0) (a : ℝ) :
    1 ≤ ‖perturb x u a‖^2 := by
  rw [perturb_norm hx hu]
  exact le_add_of_nonneg_right (by positivity)

theorem perturb_cost (hx : ‖x‖ = 1) (hu : ⟪x,u⟫_ℝ = 0) (hm : 0 ≤ M) (a : ℝ) :
    a^2*M/‖perturb x u a‖^2 ≤ a^2*M := by
  exact div_le_self (by positivity) (perturb_floor hx hu a)

theorem perturb_overlap (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hu : ⟪x,u⟫_ℝ = 0) (hv : ⟪y,v⟫_ℝ = 0)
    (h0 : ⟪x,y⟫_ℝ = c)
    (h1 : ⟪x,v⟫_ℝ = M) (h2 : ⟪u,y⟫_ℝ = M)
    (h3 : ‖u‖^2 ≤ M/g) (h4 : ‖v‖^2 ≤ M/g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hf : r ≤ c+(a+b)*M-(a+b)^2*(M/g)/2) :
    r ≤ ⟪perturb x u a,perturb y v b⟫_ℝ / (‖perturb x u a‖*‖perturb y v b‖) := by
  have hp := perturb_floor hx hu a
  have hq := perturb_floor hy hv b
  have hx' : 0 < ‖perturb x u a‖ := by nlinarith [norm_nonneg (perturb x u a)]
  have hy' : 0 < ‖perturb y v b‖ := by nlinarith [norm_nonneg (perturb y v b)]
  have hc : -(M/g) ≤ ⟪u,v⟫_ℝ := by
    linarith only [(abs_le.mp (abs_real_inner_le_norm u v)).1,h3,h4,
      sq_nonneg (‖u‖-‖v‖)]
  have hbound : r*(‖perturb x u a‖*‖perturb y v b‖) ≤
      r+(a^2+b^2)*(M/g)/2 := by
    have hh : ‖perturb x u a‖*‖perturb y v b‖ ≤ 1+(a^2+b^2)*(M/g)/2 := by
      have ht := sq_nonneg (‖perturb x u a‖-‖perturb y v b‖)
      rw [sub_sq,perturb_norm hx hu,perturb_norm hy hv] at ht
      linarith only [ht,mul_le_mul_of_nonneg_left h3 (sq_nonneg a),
        mul_le_mul_of_nonneg_left h4 (sq_nonneg b)]
    have hpos := (sq_nonneg _).trans h3
    linarith only [mul_le_mul_of_nonneg_left hh hr,
      mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ (a^2+b^2)*(M/g))]
  apply (le_div_iff₀ (mul_pos hx' hy')).mpr
  refine hbound.trans ?_
  simp only [perturb,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h0,h1,h2]
  linarith only [hf,mul_le_mul_of_nonneg_left hc (mul_nonneg ha hb)]

end ModularTime.Gowdy.LocalClock
