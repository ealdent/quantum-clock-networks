import ModularTime.AreaFollowModes

/-! Energy estimate for a moving bounded transition. The two different
norms on the right are needed for the sharp number-budget constant. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a b : ℝ} {v z : ℝ → H}

theorem quadratic_bound {x A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ t : ℝ, 2*t*x ≤ A+t^2*B) : x ≤ √A * √B := by
  rcases hb.eq_or_lt with h0|hp
  · subst B
    simp only [Real.sqrt_zero,mul_zero] at *
    by_contra! hh
    have ht := h ((A+1)/2/x)
    rw [mul_comm 2,mul_assoc, mul_comm 2,← mul_assoc, div_mul_cancel₀ _ hh.ne'] at ht
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hp.le]
  have ht := h (x/B)
  field_simp at ht
  nlinarith only [ht]

def action (a b : ℝ) (v : ℝ → H) := ∫ u in a..b, ‖v u‖^2

omit [InnerProductSpace ℝ H] in
theorem action_nonneg (hab : a ≤ b) (v : ℝ → H) : 0 ≤ action a b v :=
  intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _

theorem pairing (hab : a ≤ b) (hv : Continuous v) (hz : Continuous z) :
    (∫ u in a..b, ⟪v u,z u⟫_ℝ) ≤ √(action a b v)*√(action a b z) := by
  apply quadratic_bound (action_nonneg hab _) (action_nonneg hab _)
  intro t
  have h0 := (hv.norm.pow 2).intervalIntegrable (μ:=volume) a b
  have h1 := ((hz.norm.pow 2).intervalIntegrable (μ:=volume) a b).const_mul (t^2)
  have h2 := ((hv.inner (𝕜:=ℝ) hz).intervalIntegrable (μ:=volume) a b).const_mul (2*t)
  unfold action
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h0 h1]
  refine intervalIntegral.integral_mono_on hab h2 (h0.add h1) fun u _ => ?_
  have h := sq_nonneg ‖v u-t • z u‖
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,norm_eq_abs,sq_abs] at h
  linarith only [h]

variable {A B D : ℝ → H →L[ℝ] H} {q : ℝ → H}

theorem integrated_derivative (hd : ∀ u, HasDerivAt q (v u) u)
    (hl : ∀ u, HasDerivAt A (D u) u)
    (ha : ∀ u x y, ⟪B u x,y⟫_ℝ = ⟪x,A u y⟫_ℝ)
    (hv : Continuous v) (hb : Continuous B) (hc : Continuous D)
    (h0 : q a = 0) (h1 : q b = 0) :
    (∫ u in a..b, -⟪q u,D u (q u)⟫_ℝ) =
      (∫ u in a..b, ⟪v u,A u (q u)⟫_ℝ)+(∫ u in a..b, ⟪v u,B u (q u)⟫_ℝ) := by
  have hq := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have he := continuous_iff_continuousAt.mpr fun u => (hl u).continuousAt
  have hi := (hq.inner (𝕜:=ℝ) (hc.clm_apply hq)).intervalIntegrable (μ:=volume) a b
  have hj := (hv.inner (𝕜:=ℝ) (he.clm_apply hq)).intervalIntegrable (μ:=volume) a b
  have hk := (hv.inner (𝕜:=ℝ) (hb.clm_apply hq)).intervalIntegrable (μ:=volume) a b
  have ht : ∀ u, HasDerivAt (fun t => ⟪q t,A t (q t)⟫_ℝ)
      (⟪q u,D u (q u)⟫_ℝ+(⟪v u,A u (q u)⟫_ℝ+⟪v u,B u (q u)⟫_ℝ)) u := by
    intro u
    have hh : HasDerivAt (fun t => ⟪q t,A t (q t)⟫_ℝ)
        (⟪q u,D u (q u)+A u (v u)⟫_ℝ+⟪v u,A u (q u)⟫_ℝ) u :=
      ContinuousLinearMap.hasDerivAt_of_bilinear (B:=innerSL ℝ)
        (hd u) ((hl u).clm_apply (hd u))
    convert hh using 1
    rw [inner_add_right,← ha u (q u) (v u),real_inner_comm (B u (q u)) (v u)]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => ht u) (hi.add (hj.add hk))
  rw [intervalIntegral.integral_add hi (hj.add hk),intervalIntegral.integral_add hj hk,
      h0,h1,inner_zero_left,inner_zero_left] at h
  rw [intervalIntegral.integral_neg]
  linarith

end ModularTime.Gowdy.Follow
