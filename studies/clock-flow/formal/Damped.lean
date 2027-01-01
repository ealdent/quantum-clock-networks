import ClockFlow.SignedSupport

/-! A low-response interval certified by a sequence of static samples.
After y=exp(-t), these are Laplace samples at n+s+2. -/
noncomputable section
namespace ClockFlow.Support
open Real MeasureTheory
variable {f : ℝ → ℝ} {A s : ℝ}

def density (s : ℝ) (f : ℝ → ℝ) (y : ℝ) := y*exp (s*log y)*f (-log y)

def Samples (s : ℝ) (f : ℝ → ℝ) :=
  ∀ r ∈ Set.Ioo (exp (-1)) 1, ∃ C, Moments (density s f) C r

theorem regular (hf : Continuous f) (p : 0 < A)
    (growth : ∀ x, 0 ≤ x → |f x| ≤ A * exp (s*x)) : Continuous (density s f) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases z : y = 0
  · subst y
    rw [Metric.continuousAt_iff]
    intro ε he
    refine ⟨min 1 (ε/A),by positivity,?_⟩
    intro x hx
    rw [Real.dist_eq,sub_zero,lt_min_iff] at hx
    have u : log x ≤ 0 := by rw [← log_abs]; exact log_nonpos (abs_nonneg _) hx.1.le
    rw [Real.dist_eq,density,density,zero_mul,zero_mul,sub_zero,abs_mul,abs_mul,
      abs_of_pos (exp_pos _)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (growth _ (neg_nonneg.mpr u)) (by positivity))
    rw [mul_neg,exp_neg]
    convert (lt_div_iff₀ p).mp hx.2 using 1
    field_simp
  have h : ContinuousAt log y := continuousAt_id.log z
  have e := Real.continuous_exp.continuousAt.comp (x := y) (continuousAt_const (y := s) |>.mul h)
  exact (continuousAt_id.mul e).mul (hf.continuousAt.comp h.neg)

theorem separation (hf : Continuous f) (p : 0 < A)
    (growth : ∀ x, 0 ≤ x → |f x| ≤ A*exp (s*x)) (samples : Samples s f) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, f x = 0 := by
  change Set.EqOn f (fun _ => 0) (Set.Icc (0:ℝ) 1)
  rw [← closure_Ico zero_ne_one]
  apply Set.EqOn.closure _ hf continuous_const
  intro x hx
  have h := exp_lt_exp.mpr (neg_lt_neg hx.2)
  obtain ⟨r,a,b⟩ := exists_between h
  have lo := (exp_pos _).trans a
  have hi := exp_le_one_iff.mpr (neg_nonpos.mpr hx.1)
  obtain ⟨C,m⟩ := samples r ⟨a,b.trans_le hi⟩
  have e := m.vanish (regular hf p growth) lo (exp (-x)) ⟨(exp_pos _).le,hi⟩ b
  rw [density,log_exp,neg_neg] at e
  exact (mul_eq_zero.mp e).resolve_left (by positivity)

end ClockFlow.Support
