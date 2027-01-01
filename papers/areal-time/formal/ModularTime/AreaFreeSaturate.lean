import ModularTime.AreaFreeBranch

/-! Attaining profiles from the integrated angular cost. The velocity
of the two-component unit vector is computed in the weighted metric,
not in the metric of its second component alone. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory
set_option maxHeartbeats 1800000
variable {c r k t z : ℝ}

theorem branch_identity (hc : 0 ≤ c) (hz : z ∈ Ioo (0:ℝ) 1) (k : ℝ) :
    (-k*z/toll c z/(2*√z))^2+c*(-(-k*z/toll c z)/(2*√(1-z)))^2 = k^2*z := by
  have h1 := hz.1
  have h2 := sub_pos.mpr hz.2
  have h3 := div_nonneg (mul_nonneg hc h1.le) h2.le
  simp only [div_pow,mul_pow,neg_sq,toll,Real.sq_sqrt (add_nonneg zero_le_one h3),
    Real.sq_sqrt h2.le,Real.sq_sqrt h1.le]
  have h4 : 0 < 1+c*z/(1-z) := by positivity
  field_simp

theorem saturate (hc : 0 ≤ c) (hr : r ∈ Ioc (0:ℝ) (1/2)) (hk : 0 < k) :
    ∃ F G f g : ℝ → ℝ, F 0^2 = r ∧
      (∀ x ≥ 0, F x^2+G x^2 = 1 ∧ HasDerivAt F (f x) x ∧ HasDerivAt G (g x) x) ∧
      ∀ t ≥ 0, k*mass t F ≤ action c r ∧
        (∫ x in Ioc 0 t, f x^2+c*g x^2) = k^2*mass t F ∧
        (∫ x in Ioc 0 t, f x^2+c*g x^2) ≤ k*action c r := by
  obtain ⟨p,h⟩ := make_branch hc hr hk
  have hp (x : ℝ) (hx : 0 ≤ x) : p x ∈ Ioo (0:ℝ) 1 :=
    ⟨(h.prob x hx).1,(h.prob x hx).2.trans_lt (hr.2.trans_lt (by norm_num))⟩
  let F (x : ℝ) := √(p x)
  let G (x : ℝ) := √(1-p x)
  let f (x : ℝ) := -k*p x/toll c (p x)/(2*F x)
  let g (x : ℝ) := -(-k*p x/toll c (p x))/(2*G x)
  have he (x : ℝ) (hx : 0 ≤ x) : F x^2 = p x := sq_sqrt (hp x hx).1.le
  refine ⟨F,G,f,g,(he 0 le_rfl).trans h.start,?_,?_⟩
  · intro x hx
    have hj := hp x hx
    have hn := sub_pos.mpr hj.2
    refine ⟨?_,(h.dp x hx).sqrt hj.1.ne',((h.dp x hx).const_sub 1).sqrt hn.ne'⟩
    unfold G
    rw [he x hx,sq_sqrt hn.le,add_sub_cancel]
  intro t ht
  have h0 : 0 < action c (p t) := by
    have hi := action_increasing hc (a:=0) le_rfl (hp t ht).2 (hp t ht).1
    simpa only [action,intervalIntegral.integral_same] using hi
  have h1 : k*mass t F ≤ action c r :=
    (h.cost hc hr.2 ht).le.trans (sub_le_self _ h0.le)
  have h2 : (∫ x in Ioc 0 t, f x^2+c*g x^2) = k^2*mass t F := by
    unfold mass
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    change f x^2+c*g x^2 = k^2*F x^2
    rw [he x hx.1.le]
    exact branch_identity hc (hp x hx.1.le) k
  refine ⟨h1,h2,?_⟩
  rw [h2,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 hk.le

end ModularTime.Gowdy.Window
