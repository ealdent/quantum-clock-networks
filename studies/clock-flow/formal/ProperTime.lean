import ClockFlow.PositiveCone

/-! A timelike displacement has two positive null lengths a=u, b=-v.
Minimize the frequency of a packet over all modular boosts. The normalized
minimum is independent of the packet, without a mass gap premise. -/
noncomputable section
namespace ClockFlow.Wedge
variable {u v x y r : ℝ}

open Real
variable {a b p q : ℝ}

def duration (a b : ℝ) := √(a*b)

def rate (p q a b r : ℝ) := a*(r*p)+b*(q/r)

def redshift (p q a b : ℝ) := 2*√(a*b*p*q)

theorem slow (g : 0 < p) (d : 0 < q) (h : 0 < a) (k : 0 < b)
    (t : 0 < r) : redshift p q a b ≤ rate p q a b r := by
  unfold redshift rate
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity)]
  have e : (a*(r*p))*(b*(q/r))=a*b*p*q := by field_simp
  nlinarith only [e,sq_nonneg (a*(r*p)-b*(q/r))]

theorem rest (g : 0 < p) (d : 0 < q) (h : 0 < a) (k : 0 < b) :
    IsLeast {s | ∃ r, 0 < r ∧ rate p q a b r = s} (redshift p q a b) := by
  refine ⟨?_,?_⟩
  · let r := √(b*q/(a*p))
    have t : 0 < r := by unfold r; positivity
    have e : a*(r*p)=b*(q/r) := by
      have m : r^2=b*q/(a*p) := sq_sqrt (by positivity)
      rw [← mul_div_assoc,eq_div_iff t.ne']
      convert (div_eq_iff (show 0 < a*p by positivity).ne').mp m.symm |>.symm using 1
      ring
    refine ⟨r,t,?_⟩
    unfold rate redshift
    rw [← sq_eq_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity)]
    have f : (a*(r*p))*(b*(q/r))=a*b*p*q := by field_simp
    nlinarith only [f,congrArg (fun z : ℝ => z^2) (sub_eq_zero.mpr e)]
  · rintro _ ⟨r,t,rfl⟩
    exact slow g d h k t

theorem packet_free (g : 0 < p) (d : 0 < q) (h : 0 < a) (k : 0 < b) :
    redshift p q a b / redshift p q 1 1 = duration a b := by
  simp only [redshift,duration,one_mul]
  rw [mul_assoc (a*b),sqrt_mul (by positivity)]
  field_simp

theorem norm_unique (T : ℝ → ℝ → ℝ) (one : T 1 1 = 1)
    (scale : ∀ r, 0 < r → T r r = r*T 1 1)
    (boost : ∀ r a b, 0 < r → T (r*a) (b/r) = T a b)
    (h : 0 < a) (k : 0 < b) : T a b = duration a b := by
  have d : 0 < duration a b := by unfold duration; positivity
  have g := boost (duration a b/a) a b (div_pos d h)
  rw [div_mul_cancel₀ _ h.ne',show b/(duration a b/a) = duration a b by
    rw [div_div_eq_mul_div,div_eq_iff d.ne',← sq,mul_comm]
    exact (sq_sqrt (by positivity)).symm,scale _ d,one,mul_one] at g
  exact g.symm

theorem interval (t x : ℝ) (p : |x| ≤ t) : duration (t+x) (t-x)^2 = t^2-x^2 := by
  obtain ⟨a,b⟩ := abs_le.mp p
  rw [duration,sq_sqrt (mul_nonneg (by linarith : 0 ≤ t+x) (by linarith))]
  ring

end ClockFlow.Wedge
