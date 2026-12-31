import TorusCanonicalAutonomousTransport
/-! # Finite coupling cost of the autonomous clock -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
open Filter Set Successive Trigger
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 750000

variable {ι κ : Type} [Fintype ι] {A : ι → Type} [∀ i, Fintype (A i)]
    {m : Program A κ} {V : Pathway A} {idx : ℕ → ι}
variable {d : ℕ}

private theorem sum_endpoints (i : Fin d) (f : Face d → ℝ) :
    ∑ S, (f (insert i S) + f (S.erase i)) = 2 * ∑ S, f S := by
  have he : ∑ S, f (toggle i S) = ∑ S, f S :=
    Fintype.sum_equiv (Function.Involutive.toPerm (toggle i) (toggle_twice i)) _ _ fun _ => rfl
  rw [two_mul]
  conv_rhs => rhs; rw [←he]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · rw [toggle,if_pos hi,Finset.insert_eq_of_mem hi]
  · rw [toggle,if_neg hi,Finset.erase_eq_of_notMem hi,add_comm]

omit [Fintype ι] in
theorem cube_form_bound (h : Route m idx) (z : Cube A idx d) :
    (⟪z,constraint (cube h d) z⟫_ℂ).re ≤ (4*d:ℝ)*‖z‖^2 := by
  rw [constraint_form,Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin d, 4*‖z‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have he := sum_endpoints i (fun S => ‖z S‖^2)
      rw [← PiLp.norm_sq_eq_of_L2] at he
      rw [show 4*‖z‖^2 = 2*(2*‖z‖^2) by ring,←he,Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      let e := (cube h d).link (S,i)
      change ‖e.error z‖^2 ≤ 2*(‖z e.dst‖^2+‖z e.src‖^2)
      rw [Link.error_at]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      rw [LinearIsometry.norm_map]
      nlinarith [sq_nonneg (‖z e.dst‖-‖z e.src‖)]
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem constraint_bound [Fintype κ] {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x, (⟪x,constraint m x⟫_ℂ).re ≤ C*‖x‖^2) : ‖constraint m‖ ≤ C := by
  have hq (x : Book A) :
      Real.sqrt (∑ e, ‖(m.link e).error x‖^2) ≤ Real.sqrt C * ‖x‖ := by
    rw [←constraint_form]
    refine (Real.sqrt_le_sqrt (h x)).trans_eq ?_
    rw [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)]
  have hb (x y : Book A) : ‖⟪x,constraint m y⟫_ℂ‖ ≤ C*‖x‖*‖y‖ := by
    rw [constraint,ContinuousLinearMap.sum_apply,inner_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ e, ‖(m.link e).error x‖ * ‖(m.link e).error y‖ := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
        exact norm_inner_le_norm _ _
      _ ≤ _ := by
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
        refine (mul_le_mul (hq x) (hq y) (by positivity) (by positivity)).trans_eq ?_
        calc
          _ = (Real.sqrt C)^2 * ‖x‖ * ‖y‖ := by ring
          _ = _ := by rw [Real.sq_sqrt hc]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  have hh := hb (constraint m x) x
  have hl := (Complex.re_le_norm _).trans hh
  have heq : (⟪constraint m x,constraint m x⟫_ℂ).re = ‖constraint m x‖^2 :=
    inner_self_eq_norm_sq (𝕜:=ℂ) _
  rw [heq] at hl
  rcases eq_or_lt_of_le (norm_nonneg (constraint m x)) with he|he
  · rw [←he]; positivity
  apply le_of_mul_le_mul_left _ he
  linarith

omit [Fintype ι] in
theorem cube_norm_bound (h : Route m idx) (d : ℕ) :
    ‖constraint (cube h d)‖ ≤ (4*d : ℝ) :=
  constraint_bound (by positivity) (cube_form_bound h)

#print axioms cube_form_bound
#print axioms constraint_bound
#print axioms cube_norm_bound

end ADM.Quantum.Osgood.Quadratic.Canonical.Autonomous
