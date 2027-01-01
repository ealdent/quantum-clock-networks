import TorusSharpPeakLimits

/-! # Gaussian tail control and the maximum dichotomy for plateau observables -/
noncomputable section
namespace ADM.Quantum.Sharp
open Filter Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 520000

variable {f : ℝ → ℝ} {C R d t u : ℝ}

/-- On the half-line x ≤ R the ratio of the two kernels is largest at R. -/
private theorem kernel_compare {x : ℝ} (hx : x ≤ R) (hu : u ≤ t) :
    kernel x t ≤ kernel x u * Real.exp ((t-u)*(2*R-(t+u)/2)) := by
  rw [kernel,kernel,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)]

/-- Comparison with any earlier center. The two kernels are normalized and
the difference from the plateau is supported on the left of R. -/
theorem plateau_compare (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hR : ∀ x, R ≤ x → f x = d) (hu : u ≤ t) :
    |d - smear f t| ≤ 2*C * Real.exp ((t-u)*(2*R-(t+u)/2)) := by
  have hd : |d| ≤ C := by rw [← hR R le_rfl]; exact hC _
  have hc : 0 ≤ C := (abs_nonneg _).trans hd
  let b := Real.exp ((t-u)*(2*R-(t+u)/2))
  have he : d - smear f t = ∫ x, kernel x t * (d - f x) := by
    simp only [mul_sub,smear]
    rw [integral_sub ((Peak.integrable t).mul_const d) (Peak.weighted hf hC t),
      integral_mul_const,kernel_integral,one_mul]
  rw [he,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((Peak.integrable u).mul_const (2*C*b)) ?_).trans_eq ?_
  · refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Peak.positive _ _)]
    rcases le_total x R with h|h
    · have hdiff : |d - f x| ≤ 2*C :=
        (abs_sub _ _).trans ((add_le_add hd (hC x)).trans_eq (two_mul C).symm)
      refine (mul_le_mul (kernel_compare h hu) hdiff (abs_nonneg _)
        (mul_nonneg (Peak.positive _ _).le (Real.exp_pos _).le)).trans_eq ?_
      dsimp only [b]
      ring
    rw [hR x h,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (Peak.positive _ _).le (mul_nonneg (by positivity) (Real.exp_pos _).le)
  · rw [integral_mul_const,kernel_integral,one_mul]

theorem plateau_bound (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hR : ∀ x, R ≤ x → f x = d) (ht : 0 ≤ t) :
    |d - smear f t| ≤ 2*C * Real.exp (-(t^2)/2 + 2*t*R) := by
  rw [show -(t^2)/2 + 2*t*R = (t-0)*(2*R-(t+0)/2) by ring]
  exact plateau_compare hf hC hR ht

/-- Placing the comparison kernel at R removes the linear loss in the
distance from the onset of the plateau. -/
theorem plateau_shifted (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hR : ∀ x, R ≤ x → f x = d) (ht : 2*R ≤ t) :
    |d - smear f t| ≤ 2*C * Real.exp (-((t-2*R)^2)/2) := by
  rw [show -((t-2*R)^2)/2 = (t-2*R)*(2*R-(t+2*R)/2) by ring]
  exact plateau_compare hf hC hR ht

theorem plateau_tail (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hR : ∀ x, R ≤ x → f x = d) :
    ∃ B > 0, ∀ᶠ t : ℝ in atTop, |d - smear f t| ≤ B * Real.exp (-(t^2)/3) := by
  have hc := (abs_nonneg _).trans (hC R)
  refine ⟨2*C+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (12*R)] with t ht hu
  refine (plateau_bound hf hC hR ht).trans (mul_le_mul
    (le_add_of_nonneg_right zero_le_one) (Real.exp_le_exp.mpr ?_)
    (Real.exp_pos _).le (by positivity))
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr hu)]

/-- The dichotomy itself requires limits only, without any shape hypothesis. -/
theorem smear_max (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hp : Tendsto f atTop (𝓝 d)) (hn : Tendsto f atBot (𝓝 (-d))) (hd : 0 < d) :
    (∀ t, smear f t ≤ d) ∨ ∃ t₀ : ℝ, (∀ t, smear f t ≤ smear f t₀) ∧ d < smear f t₀ := by
  by_cases h : ∀ t, smear f t ≤ d
  · exact Or.inl h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have ht : ∀ᶠ t in cocompact ℝ, smear f t ≤ smear f x := by
    rw [cocompact_eq_atBot_atTop,eventually_sup]
    exact ⟨(smear_atBot hf hC hn).eventually (ge_mem_nhds ((neg_lt_self hd).trans hx)),
      (smear_atTop hf hC hp).eventually (ge_mem_nhds hx)⟩
  obtain ⟨t₀,hm⟩ := (smear_continuous hf hC).exists_forall_ge' x ht
  exact Or.inr ⟨t₀,hm,hx.trans_le (hm x)⟩

theorem plateau_max (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (hR : ∀ x, R ≤ x → f x = d) (hn : Tendsto f atBot (𝓝 (-d))) (hd : 0 < d) :
    (∀ t, smear f t ≤ d) ∨ ∃ t₀ : ℝ, (∀ t, smear f t ≤ smear f t₀) ∧ d < smear f t₀ := by
  refine smear_max hf hC (tendsto_const_nhds.congr' ?_) hn hd
  exact (eventually_ge_atTop R).mono fun x hx => (hR x hx).symm

#print axioms plateau_compare
#print axioms plateau_bound
#print axioms plateau_shifted
#print axioms plateau_tail
#print axioms smear_max
#print axioms plateau_max
end ADM.Quantum.Sharp
