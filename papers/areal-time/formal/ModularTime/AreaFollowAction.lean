import ModularTime.AreaFollowIntegral

/-! Explicit estimate for a band test of a normalized differentiable
clock path with Dirichlet endpoints. T is its vacuum sensitivity, e
the square root of its instantaneous pair cost. -/
noncomputable section
namespace ModularTime.Gowdy.Follow
open Real Set MeasureTheory
open scoped InnerProductSpace
set_option maxHeartbeats 1800000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a b T C : ℝ} {v q z : ℝ → H} {e : ℝ → ℝ}
  {A B D : ℝ → H →L[ℝ] H}

omit [InnerProductSpace ℝ H] in
theorem upper_action (hab : a ≤ b) (hz : Continuous z) (he : Continuous e)
    (h : ∀ u ∈ Icc a b, ‖z u‖^2 ≤ T*(e u)^2) :
    action a b z ≤ T*action a b e := by
  simp only [action,Real.norm_eq_abs,sq_abs,← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab
    ((hz.norm.pow 2).intervalIntegrable _ _) (((he.pow 2).intervalIntegrable _ _).const_mul _) h

omit [InnerProductSpace ℝ H] in
theorem creation_action (hab : a ≤ b) (hq : Continuous q) (hv : Continuous v)
    (hz : Continuous z) (h0 : action a b q = 1)
    (h : ∀ u ∈ Icc a b, ‖z u‖^2 ≤ ‖v u‖^2+T*‖q u‖^2) :
    action a b z ≤ action a b v+T := by
  have hf := (hv.norm.pow 2).intervalIntegrable (μ:=volume) a b
  have hg := ((hq.norm.pow 2).intervalIntegrable (μ:=volume) a b).const_mul T
  have ht := intervalIntegral.integral_mono_on hab ((hz.norm.pow 2).intervalIntegrable _ _)
    (hf.add hg) h
  rw [intervalIntegral.integral_add hf hg,intervalIntegral.integral_const_mul,
    show (∫ u in a..b, ‖q u‖^2) = 1 from h0,mul_one] at ht
  exact ht

theorem slope_integral (hab : a ≤ b) (hq : Continuous q) (hc : Continuous D)
    (he : Continuous e) (h0 : action a b q = 1) (hC : 0 ≤ C)
    (h : ∀ u ∈ Icc a b, T*‖q u‖^2-C*√T*(‖q u‖*e u) ≤ -⟪q u,D u (q u)⟫_ℝ) :
    T-C*√T*√(action a b e) ≤ ∫ u in a..b, -⟪q u,D u (q u)⟫_ℝ := by
  have h1 := ((hq.norm.pow 2).intervalIntegrable (μ:=volume) a b).const_mul T
  have h2 := ((hq.norm.mul he).intervalIntegrable (μ:=volume) a b).const_mul (C*√T)
  have h3 := (hq.inner (𝕜:=ℝ) (hc.clm_apply hq)).neg.intervalIntegrable (μ:=volume) a b
  have ht := intervalIntegral.integral_mono_on hab (h1.sub h2) h3 h
  rw [intervalIntegral.integral_sub h1 h2,intervalIntegral.integral_const_mul,
    show (∫ u in a..b, ‖q u‖^2) = 1 from h0,mul_one,intervalIntegral.integral_const_mul] at ht
  have hp := pairing hab hq.norm he
  have hv : action a b (fun u => ‖q u‖) = 1 := by simpa [action] using h0
  rw [hv,Real.sqrt_one,one_mul] at hp
  have ha (r s : ℝ) : ⟪r,s⟫_ℝ = r*s := by rw [real_inner_comm];rfl
  simp only [ha] at hp
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ C*√T)) T).trans ht

theorem path_estimate (hab : a ≤ b) (hT : 0 < T) (hC : 0 ≤ C)
    (hd : ∀ u, HasDerivAt q (v u) u) (hl : ∀ u, HasDerivAt A (D u) u)
    (ha : ∀ u x y, ⟪B u x,y⟫_ℝ = ⟪x,A u y⟫_ℝ)
    (hv : Continuous v) (hb : Continuous B) (hc : Continuous D) (he : Continuous e)
    (h0 : q a = 0) (h1 : q b = 0) (hm : action a b q = 1)
    (hu : ∀ u ∈ Icc a b, ‖A u (q u)‖^2 ≤ T*(e u)^2)
    (hw : ∀ u ∈ Icc a b, ‖B u (q u)‖^2 ≤ ‖A u (q u)‖^2+T*‖q u‖^2)
    (hs : ∀ u ∈ Icc a b, T*‖q u‖^2-C*√T*(‖q u‖*e u) ≤ -⟪q u,D u (q u)⟫_ℝ) :
    √T ≤ √(action a b v)*(√(action a b e)+√(1+action a b e))+C*√(action a b e) := by
  have hq := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have ht := continuous_iff_continuousAt.mpr fun u => (hl u).continuousAt
  have hn := action_nonneg hab e
  have hl₁ := upper_action hab (ht.clm_apply hq) he hu
  have hl₂ := creation_action hab hq (ht.clm_apply hq) (hb.clm_apply hq) hm hw
  have hh := slope_integral hab hq hc he hm hC hs
  rw [integrated_derivative hd hl ha hv hb hc h0 h1] at hh
  have hw' := hl₂.trans ((add_le_add_right hl₁ T).trans_eq (show T*action a b e+T =
    T*(1+action a b e) by ring))
  have hs₁ := Real.sqrt_le_sqrt hl₁
  have hs₂ := Real.sqrt_le_sqrt hw'
  rw [Real.sqrt_mul hT.le] at hs₁ hs₂
  have hy := hh.trans (add_le_add
    ((pairing hab hv (ht.clm_apply hq)).trans
      (mul_le_mul_of_nonneg_left hs₁ (Real.sqrt_nonneg _)))
    ((pairing hab hv (hb.clm_apply hq)).trans
      (mul_le_mul_of_nonneg_left hs₂ (Real.sqrt_nonneg _))))
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hT)
  linarith only [hy,Real.sq_sqrt hT.le]

end ModularTime.Gowdy.Follow
